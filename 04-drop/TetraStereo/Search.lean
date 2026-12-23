module
public import TetraStereo.Dip

@[expose] public section
/-!
# Graviterra · Integer certificates for the four-probe upper bounds
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

To query a parity, handle every possible contact of that parity. Also
allow the parity to be absent, while there is space for another omission.
A point can be discarded when a nonnegative combination with previous
contacts is an affordable ray and uses two distinct contacts.
-/
namespace Graviterra.Four
open Finset Graviterra.Uniform
open scoped Classical

def digit (c : ℕ) : Q := ⟨c%2,c/2%2,c/4%2,c/8%2⟩

def deltas : List Q :=
  [⟨0,0,0,0⟩,
   ⟨0,0,0,1⟩,
   ⟨0,0,0,2⟩,
   ⟨0,0,1,0⟩,
   ⟨0,0,1,1⟩,
   ⟨0,0,2,0⟩,
   ⟨0,1,0,0⟩,
   ⟨0,1,0,1⟩,
   ⟨0,1,1,0⟩,
   ⟨0,2,0,0⟩,
   ⟨1,0,0,0⟩,
   ⟨1,0,0,1⟩,
   ⟨1,0,1,0⟩,
   ⟨1,1,0,0⟩,
   ⟨2,0,0,0⟩]

def choices (N c : ℕ) : List Q :=
  (deltas.map (fun d => plus (digit c) (times 2 d))).filter (fun x => wt x ≤ N)

private theorem exhaustive {N : ℕ} (cap : N ≤ 6) {x : Q} (hx : useful x)
    (small : wt x ≤ N) : x ∈ choices N (code x) := by
  have h : wt x ≤ 6 := small.trans cap
  unfold wt at h
  unfold useful at hx
  let u : Q := ⟨x.a/2,x.b/2,x.c/2,x.d/2⟩
  have le : wt u ≤ 2 := by simp only [wt,u]; omega
  have mem (d : Q) (hd : wt d ≤ 2) : d ∈ deltas := by
    have check : ∀ a b c f : Fin 3, a.val+b.val+c.val+f.val ≤ 2 →
        Q.mk a.val b.val c.val f.val ∈ deltas := by decide +kernel
    unfold wt at hd
    exact check ⟨d.a,by omega⟩ ⟨d.b,by omega⟩ ⟨d.c,by omega⟩ ⟨d.d,by omega⟩ hd
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨u,mem u le,?_⟩,decide_eq_true small⟩
  cases x
  simp only [digit,code,plus,times,u]
  congr <;> omega

def pick (s : List Q) (x : Q) (n : ℕ) := s[n]?.getD x

def bad (N : ℕ) (s : List Q) (x : Q) (n : ℕ) : Bool :=
  let y := pick s x (n%16)
  let u := pick s x (n/16%16)
  let z := pick s x (n/256%16)
  let a := n/4096%4096
  let b := n/16777216%4096
  let c := n/68719476736%4096
  let d := n/281474976710656%4096
  (0 < a) && (0 < b) && (decide (x ≠ y)) &&
    cheap N (plus (plus (times a x) (times b y)) (plus (times c u) (times d z)))

private theorem never_bad {N : ℕ} {U : Finset Q} (ok : Clean N U)
    {s : List Q} (prev : ∀ p ∈ s, p ∈ U) {x : Q} (now : x ∈ U) (n) :
    bad N s x n = false := by
  have get (i) : pick s x i ∈ U := by
    unfold pick
    by_cases h : i < s.length
    · simp [h,prev _ (List.getElem_mem h)]
    simp [List.getElem?_eq_none (Nat.le_of_not_lt h),now]
  by_contra! h
  simp only [Bool.not_eq_false,bad,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,e⟩,w⟩ := h
  have forbid {a b : ℕ} (c d : ℕ) {y u z : Q} (pa : 0 < a) (pb : 0 < b)
      (ne : x ≠ y) (hy : y ∈ U) (hu : u ∈ U) (hz : z ∈ U) :
      ¬ cheap N (plus (plus (times a x) (times b y)) (plus (times c u) (times d z))) := by
    intro bad
    obtain ⟨r,pr,cr,eq⟩ := affordable bad
    obtain ⟨f,neg,add,mul,nn,pos⟩ := ok r pr cr
    have gain := congrArg f eq
    simp only [add,mul] at gain
    have pa' : (1:ℝ) ≤ a := by exact_mod_cast pa
    have pb' : (1:ℝ) ≤ b := by exact_mod_cast pb
    have t := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (nn _ hu)
    have u := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (nn _ hz)
    have left : 0 < (a:ℝ)*f x+(b:ℝ)*f y := by
      linarith [mul_le_mul_of_nonneg_right pa' (nn _ now),
        mul_le_mul_of_nonneg_right pb' (nn _ hy),pos _ now _ hy ne]
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg).not_gt
      ((add_pos_of_pos_of_nonneg left (add_nonneg t u)).trans_eq gain)
  exact forbid _ _ a b e (get _) (get _) (get _) w

def remaining (N : ℕ) (s : List Q) (n : ℕ) : List Q → List Q
  | [] => []
  | x::xs =>
    let tail := remaining N s (n/1152921504606846976) xs
    if bad N s x n then tail else x::tail

private theorem retained {N : ℕ} {U : Finset Q} (ok : Clean N U)
    {s : List Q} (prev : ∀ p ∈ s, p ∈ U) {x : Q} (now : x ∈ U)
    (xs : List Q) (n : ℕ) (mem : x ∈ xs) :
    x ∈ remaining N s n xs := by
  induction xs generalizing n with
  | nil => simp at mem
  | cons y ys ih =>
    rw [remaining]
    rcases List.mem_cons.mp mem with rfl|tail
    · simp [never_bad ok prev now]
    have := ih (n/1152921504606846976) tail
    split <;> simp [this]

inductive Search where
  | endBranch
  | ask (p flags : ℕ) (absent present : Search)
  | both (hit tail : Search)

def run (N m : ℕ) (s : List Q) (miss : List ℕ) (pending : Option (List Q)) : Search → Bool
  | .endBranch => match pending with
    | none => decide (m < miss.length)
    | some xs => xs.isEmpty
  | .ask p bits absent present =>
    decide (pending = none) && (0 < p) && (p < 16) && decide (p ∉ miss) &&
    run N m s (p::miss) none absent &&
    run N m s miss (some (remaining N s bits (choices N p))) present
  | .both hit tail => match pending with
    | some (x::xs) => run N m (x::s) miss none hit && run N m s miss (some xs) tail
    | _ => false

private def pool : Finset ℕ := (range 16).erase 0

private theorem impossible {N m : ℕ} {U : Finset Q} (ok : Clean N U)
    (cap : N ≤ 6) (valid : ∀ x ∈ U, useful x ∧ wt x ≤ N)
    (allowed : (pool \ U.image code).card ≤ m)
    (z : Search) (s : List Q) (miss : List ℕ) (pending : Option (List Q))
    (prev : ∀ p ∈ s, p ∈ U) (noDup : miss.Nodup)
    (omitted : ∀ p ∈ miss, p ∈ pool \ U.image code)
    (live : ∀ xs, pending = some xs → ∃ x ∈ U, x ∈ xs) :
    run N m s miss pending z ≠ true := by
  induction z generalizing s miss pending with
  | endBranch =>
    cases pending with
    | none =>
      have sub : miss.toFinset ⊆ pool \ U.image code :=
        fun x hx => omitted _ (List.mem_toFinset.mp hx)
      have le := (card_le_card sub).trans allowed
      rw [List.toFinset_card_of_nodup noDup] at le
      simp [run,le]
    | some xs =>
      obtain ⟨x,_,hx⟩ := live xs rfl
      cases xs <;> simp_all [run]
  | ask p flags absent present ih1 ih2 =>
    intro h
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨_,lo⟩,hi⟩,new⟩,all⟩,branches⟩ := h
    by_cases inUse : p ∈ U.image code
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp inUse
      refine ih2 _ _ _ prev noDup omitted ?_ branches
      intro xs eq
      cases eq
      exact ⟨x,hx,retained ok prev hx _ _ (exhaustive cap (valid _ hx).1 (valid _ hx).2)⟩
    refine ih1 _ _ _ prev (List.nodup_cons.mpr ⟨new,noDup⟩) ?_ (by simp) all
    intro c hc
    rcases List.mem_cons.mp hc with rfl|hc
    · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨lo.ne',mem_range.mpr hi⟩,inUse⟩
    exact omitted _ hc
  | both hit tail ih1 ih2 =>
    intro h
    rcases pending with _|(_|⟨x,xs⟩)
    · simp [run] at h
    · simp [run] at h
    rw [run,Bool.and_eq_true] at h
    obtain ⟨y,hy,mem⟩ := live _ rfl
    rcases List.mem_cons.mp mem with rfl|mem
    · refine ih1 _ _ _ ?_ noDup omitted (by simp) h.1
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact hy
      exact prev _ hp
    exact ih2 _ _ _ prev noDup omitted (by intro ls eq; cases eq; exact ⟨y,hy,mem⟩) h.2

theorem from_search {N m : ℕ} (cap : N ≤ 6) (bound_m : m ≤ 14) (proof : Search)
    (checked : run N m [] [] none proof) : H 4 N + m < 15 := by
  have bound : H 4 N ≤ 14-m := by
    apply csSup_le'
    rintro n ⟨I,D,_,_,g,dim,rfl,h⟩
    obtain ⟨U,num,ok,budget,odd,inj⟩ := reduce (Fintype.equivFinOfCardEq dim).symm g h
    have sub : U.image code ⊆ pool := by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      have := odd _ hx
      simp only [pool,mem_erase,mem_range,useful,code] at this ⊢
      omega
    by_contra! large
    have le : (pool \ U.image code).card ≤ m := by
      rw [card_sdiff_of_subset sub,card_image_of_injOn inj,num,show pool.card = 15 by decide]
      omega
    exact impossible ok cap (fun x hx => ⟨odd x hx,(budget x hx).2⟩) le proof [] [] none
      (by simp) (by simp) (by simp) (by simp) checked
  omega

end Graviterra.Four
