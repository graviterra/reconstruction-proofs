module
public import TetraStereo.Offsets
@[expose] public section
/-! Graviterra · Verified elimination of two coupled parity slots. -/
namespace Graviterra.Simple
set_option maxRecDepth 20000
set_option maxHeartbeats 900000

def seq (h hi r : ℕ) : List ℕ :=
  (List.range ((hi+h-r)/h)).map fun i => r+i*h

theorem in_seq {h hi r x : ℕ} (hp : 0 < h) (hx : x ≤ hi) (he : x % h = r) :
    x ∈ seq h hi r := by
  have eq : r + x / h * h = x := by rw [← he, Nat.mul_comm]; exact Nat.mod_add_div _ _
  apply List.mem_map.mpr
  refine ⟨x/h, List.mem_range.mpr ?_,eq⟩
  change x / h + 1 ≤ (hi+h-r)/h
  rw [Nat.le_div_iff_mul_le hp,Nat.add_mul,Nat.one_mul]
  omega

def choices (p : ℕ) (a q : V) (k : ℕ) : List V :=
  (seq 2 (q.b-p) (k/2%2)).flatMap fun b =>
    let t := base p k a b
    (seq (2*p) (q.a-p) t.a).flatMap fun x =>
    (seq (2*p) (q.c-p) t.c).flatMap fun z =>
    (seq (2*p) (q.d-p) t.d).map fun w => ⟨x,b,z,w⟩

variable {p : ℕ} {a q : V} {f : ℕ → V} {k : ℕ}
theorem occurs (h : Frame p a q f) (hk : free p a q k) : f k ∈ choices p a q k := by
  obtain ⟨A,B,C,D,r,s,t,u⟩ := h.bounded k hk
  have hp : 0 < 2*p := by have := h.positive; omega
  unfold choices
  exact List.mem_flatMap.mpr ⟨_,in_seq (by decide) (by omega) r,
    List.mem_flatMap.mpr ⟨_,in_seq hp (by omega) s,
    List.mem_flatMap.mpr ⟨_,in_seq hp (by omega) t,
    List.mem_map.mpr ⟨_,in_seq hp (by omega) u,rfl⟩⟩⟩⟩

def keep (p : ℕ) (a q : V) (xs : List (ℕ × V)) (k : ℕ) (g : V) (w : ℕ) : Bool :=
  let y : V := ⟨w%1048576,w/1048576%1048576,w/1099511627776%1048576,w/1152921504606846976%1048576⟩
  let n := w/1208925819614629174706176%1048576
  let d := w/1267650600228229401496703205376%1048576
  let x := diff y q
  outside p q (diff q g) &&
   (!(on p a y && mixed p q (diff q g) y n d) ||
    (below q y && ((k,g)::xs).all fun e => (!(e.1 == code p a x) || below e.2 x)))

theorem kept (h : Frame p a q f) (hk : free p a q k) (w : ℕ)
    {xs : List (ℕ × V)} (kn : Known f xs) : keep p a q xs k (f k) w := by
  unfold keep
  dsimp only
  rw [Bool.and_eq_true]
  refine ⟨h.exposed k hk,?_⟩
  rw [Bool.or_eq_true]
  apply (fun {P Q : Prop} (h : ¬P → Q) => (Classical.em P).elim Or.inl (Or.inr ∘ h))
  simp only [Bool.not_eq_true, Bool.and_eq_true]
  intro ht
  simp at ht
  obtain ⟨hy,hr⟩ := h.offsets k hk _ ht.1 _ _ ht.2
  refine ⟨hy,List.all_eq_true.mpr ?_⟩
  intro e he
  have ee : f e.1 = e.2 := by
    rcases List.mem_cons.mp he with rfl|he
    · rfl
    · exact kn e he
  rw [Bool.or_eq_true]
  apply (fun {P Q : Prop} (h : ¬P → Q) => (Classical.em P).elim Or.inl (Or.inr ∘ h))
  simp only [Bool.not_eq_true]
  intro eq
  simp at eq
  rwa [← ee,eq]

def remainder (p : ℕ) (a q : V) (xs : List (ℕ × V)) (k : ℕ) : List V → ℕ → List V
  | [], _ => []
  | v::vs,w =>
    let tail := remainder p a q xs k vs (w/1329227995784915872903807060280344576)
    if keep p a q xs k v w then v::tail else tail

theorem remains (h : Frame p a q f) (hk : free p a q k)
    {xs : List (ℕ × V)} (kn : Known f xs) (vs : List V) (w : ℕ) (hv : f k ∈ vs) :
    f k ∈ remainder p a q xs k vs w := by
  induction vs generalizing w with
  | nil => simp at hv
  | cons v vs ih =>
    rw [remainder]
    rcases List.mem_cons.mp hv with rfl|hv
    · simp [kept h hk w kn]
    have u := ih (w/1329227995784915872903807060280344576) hv
    split <;> simp [u]

def groupTest (p : ℕ) (a q : V) (i j : ℕ) (w : ℕ) (next : List ℕ) : Bool :=
  let xs := seeds p a q
  let rs := remainder p a q xs i (choices p a q i) w
  free p a q i && free p a q j && rs.all fun g =>
    next.any fun b => (remainder p a q ((i,g)::xs) j (choices p a q j) b).isEmpty

theorem excludes (h : Frame p a q f) (i j w : ℕ) (next : List ℕ) :
    ¬ groupTest p a q i j w next := by
  simp only [groupTest,Bool.and_eq_true]
  rintro ⟨⟨hi,hj⟩,ok⟩
  have good := remains h hi h.fixed _ w (occurs h hi)
  obtain ⟨b,_,none⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ good)
  have more : Known f ((i,f i)::seeds p a q) := by
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · rfl
    · exact h.fixed _ he
  have no := remains h hj more _ b (occurs h hj)
  simp only [List.isEmpty_iff] at none
  rw [none] at no
  exact List.not_mem_nil no

structure Cert where
  i : ℕ
  j : ℕ
  w : ℕ
  next : List ℕ

def test : List ℕ → List Cert → Bool
 | [],[] => true
 | l::ls, c::cs =>
   groupTest (l/1000000000000000000000000) (atIndex (l/1000000000000)) (atIndex l)
    c.i c.j c.w c.next && test ls cs
 | _,_ => false

def Done (ls : List ℕ) := ∀ l ∈ ls, Impossible l

theorem passed (ls : List ℕ) (cs : List Cert) (ok : test ls cs) : Done ls := by
  induction ls generalizing cs with
  | nil => simp [Done]
  | cons l ls ih =>
    cases cs with
    | nil => simp [test] at ok
    | cons c cs =>
      rw [test,Bool.and_eq_true] at ok
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact fun _ h => excludes h _ _ _ _ ok.1
      exact ih _ ok.2 _ hj

theorem joined {l r : List ℕ} (hl : Done l) (hr : Done r) : Done (l ++ r) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (hl j) (hr j)

end Graviterra.Simple
