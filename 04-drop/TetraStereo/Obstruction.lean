module
public import TetraStereo.Parity

@[expose] public section
/-!
# Graviterra · A finite obstruction checker for four-probe configurations

The search accepts a pruning step only if a sum of positive integer
multiples of two distinct contacts, possibly with a further summand,
is on an affordable ray. Pruning is justified by separation.
-/

namespace Graviterra.Four
open Finset

structure Q where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def wt (x : Q) := x.a+x.b+x.c+x.d
def plus (x y : Q) : Q := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def times (n : ℕ) (x : Q) : Q := ⟨n*x.a,n*x.b,n*x.c,n*x.d⟩
def divisor (x : Q) := (x.a.gcd x.b).gcd (x.c.gcd x.d)
def cheap (N : ℕ) (x : Q) : Bool := 0 < wt x && wt x ≤ N*divisor x

def Clean (N : ℕ) (U : Finset Q) : Prop :=
  ∀ x, 0 < wt x → wt x ≤ N →
    ∃ f : Q → ℝ, f x ≤ 0 ∧
      (∀ a b, f (plus a b) = f a + f b) ∧
      (∀ c a, f (times c a) = (c:ℝ)*f a) ∧
      (∀ p ∈ U, 0 ≤ f p) ∧ ∀ p ∈ U, ∀ q ∈ U, p ≠ q → 0 < f p + f q

lemma affordable {N : ℕ} {x : Q} (ok : cheap N x) :
    ∃ y, 0 < wt y ∧ wt y ≤ N ∧ x = times (divisor x) y := by
  simp [cheap] at ok
  let g := divisor x
  have ha : g ∣ x.a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hb : g ∣ x.b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hc : g ∣ x.c := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hd : g ∣ x.d := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  let y : Q := ⟨x.a/g,x.b/g,x.c/g,x.d/g⟩
  have eq : x = times g y := by
    simp [y,times,Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hb,
      Nat.mul_div_cancel' hc,Nat.mul_div_cancel' hd]
  have size : wt x = g * wt y := by
    conv_lhs => rw [eq]
    simp [times,wt,Nat.mul_add]
  have high : g * wt y ≤ g * N := by
    rw [← size,mul_comm]
    exact ok.2
  have pos : 0 < g * wt y := size ▸ ok.1
  exact ⟨y,(Nat.pos_of_mul_pos_left pos),Nat.le_of_mul_le_mul_left high
    (Nat.pos_of_mul_pos_right pos),eq⟩

def scales (x : Q) : List ℕ :=
  if divisor x = 3 then [1,2] else [3,6]

def extra (s : List Q) (N : ℕ) (u : Q) : Bool :=
  cheap N u || s.any fun z => (scales z).any fun n => cheap N (plus u (times n z))

def conflict (s : List Q) (N : ℕ) (x : Q) : Bool :=
  s.any fun y => decide (x ≠ y) &&
    (scales x).any fun m => (scales y).any fun n =>
      extra s N (plus (times m x) (times n y))

private lemma scale_pos {x : Q} {n : ℕ} (h : n ∈ scales x) : 0 < n := by
  unfold scales at h
  split at h <;> simp at h <;> omega

private lemma safe {N : ℕ} {U : Finset Q} (clean : Clean N U)
    {s : List Q} (prior : ∀ y ∈ s, y ∈ U) {x : Q} (now : x ∈ U) :
    conflict s N x = false := by
  by_contra! bad
  simp only [Bool.not_eq_false,conflict,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at bad
  obtain ⟨y,mem,ne,m,hm,n,hn,extra'⟩ := bad
  let point := plus (times m x) (times n y)
  have gain (f : Q → ℝ)
      (add : ∀ a b, f (plus a b) = f a + f b)
      (mul : ∀ c a, f (times c a) = (c:ℝ)*f a)
      (nonneg : ∀ p ∈ U, 0 ≤ f p)
      (positive : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → 0 < f p + f q) : 0 < f point := by
    have h1 : (1:ℝ) ≤ m := by exact_mod_cast scale_pos hm
    have h2 : (1:ℝ) ≤ n := by exact_mod_cast scale_pos hn
    unfold point
    rw [add,mul,mul]
    linarith [positive _ now _ (prior y mem) ne,mul_le_mul_of_nonneg_right h1 (nonneg _ now),
      mul_le_mul_of_nonneg_right h2 (nonneg _ (prior y mem))]
  simp only [extra,Bool.or_eq_true,List.any_eq_true] at extra'
  rcases extra' with bad|⟨z,hz,l,_,bad⟩
  · obtain ⟨w,pw,cw,e⟩ := affordable bad
    obtain ⟨f,neg,add,mul,nonneg,positive⟩ := clean w pw cw
    have hit := gain f add mul nonneg positive
    change point = _ at e
    rw [e,mul] at hit
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg).not_gt hit
  obtain ⟨w,pw,cw,e⟩ := affordable bad
  obtain ⟨f,neg,add,mul,nonneg,positive⟩ := clean w pw cw
  have h := congrArg f e
  change f (plus point _) = _ at h
  rw [add,mul,mul] at h
  have hn := mul_nonneg (Nat.cast_nonneg l) (nonneg _ (prior z hz))
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) neg).not_gt
    ((add_pos_of_pos_of_nonneg (gain f add mul nonneg positive) hn).trans_eq h)

def avoid (N : ℕ) (need : ℕ) (s : List Q) : List Q → Bool
  | [] => 0 < need
  | x::xs =>
    (need > xs.length+1) ||
    ((0 < need) && ((conflict s N x || avoid N (need-1) (x::s) xs) && avoid N need s xs))

theorem elimination {N : ℕ} {U : Finset Q} (clean : Clean N U)
    (ls : List Q) (need : ℕ) (s : List Q) (prior : ∀ y ∈ s, y ∈ U)
    (test : avoid N need s ls) : (U ∩ ls.toFinset).card < need := by
  induction ls generalizing need s with
  | nil => simpa [avoid] using test
  | cons x xs ih =>
    simp only [avoid,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test
    rcases test with big|⟨pos,take,_⟩
    · have h := card_le_card (inter_subset_right (s₁ := U) (s₂ := (x::xs).toFinset))
      exact (h.trans (List.toFinset_card_le _)).trans_lt big
    rename_i rest
    by_cases hit : x ∈ U
    · have branch := take.resolve_left (by simp [safe clean prior hit])
      have lower := ih (need-1) (x::s) (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact hit
        exact prior _ ha) branch
      have sub : U ∩ (x::xs).toFinset ⊆ insert x (U ∩ xs.toFinset) := by
        intro a ha
        simp at ha ⊢
        tauto
      have h := (card_le_card sub).trans (card_insert_le _ _)
      omega
    have sub : U ∩ (x::xs).toFinset ⊆ U ∩ xs.toFinset := by
      intro a ha
      simp at ha ⊢
      obtain ⟨aU,eq|mem⟩ := ha
      · exact (hit (eq ▸ aU)).elim
      exact ⟨aU,mem⟩
    exact (card_le_card sub).trans_lt (ih need s prior rest)

def grid (N : ℕ) : List Q :=
  let l := List.range (N+1)
  (l.flatMap fun a => l.flatMap fun b => l.flatMap fun c => l.map fun d => Q.mk a b c d).filter
    (fun x => decide (0 < wt x ∧ wt x ≤ N ∧ wt x % 2 ≠ N % 2 ∧
      (x.a%2 = 1 ∨ x.b%2 = 1 ∨ x.c%2 = 1 ∨ x.d%2 = 1)))

lemma in_grid (N : ℕ) (x : Q) (p : 0 < wt x) (q : wt x ≤ N)
    (h : wt x % 2 ≠ N % 2)
    (ne : x.a%2 = 1 ∨ x.b%2 = 1 ∨ x.c%2 = 1 ∨ x.d%2 = 1) : x ∈ grid N := by
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true ⟨p,q,h,ne⟩⟩
  unfold wt at q
  refine List.mem_flatMap.mpr ⟨x.a,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨x.b,List.mem_range.mpr (by omega),?_⟩
  refine List.mem_flatMap.mpr ⟨x.c,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨x.d,List.mem_range.mpr (by omega),rfl⟩

set_option maxHeartbeats 4000000
theorem check_three : avoid 3 5 [] (grid 3) = true := by decide +kernel
theorem check_four : avoid 4 5 [] (grid 4) = true := by decide +kernel

#print axioms check_four
end Graviterra.Four
