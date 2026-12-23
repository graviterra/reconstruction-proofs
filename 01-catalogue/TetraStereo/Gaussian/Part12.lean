module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import TetraStereo.Gaussian.Part10
public import TetraStereo.Gaussian.Part11

@[expose] public section

section ScalarPaths

/-!
# Graviterra — the cost of a path in an old linear relation

For n successive transitions the total rank is at most the rank of
the input domain plus n times the vertical rank. Reachable endpoints
need not exhaust the input domain.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {n : ℕ} {J : Type} [Fintype J]
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}

def start (R : Set (J ⊕ J → Space S)) := select Sum.inl '' R

def edge (n : ℕ) : J ⊕ J → Index (n+1) J :=
  Sum.elim (fun j => ((Fin.last n).castSucc,j)) last

def paths (R : Set (J ⊕ J → Space S)) : (n : ℕ) → Set (Index n J → Space S)
  | 0 => select first ⁻¹' start R
  | n+1 => (select prev ⁻¹' paths R n) ∩ (select (edge n) ⁻¹' R)

theorem start_old (hr : D.has R) : D.has (start R) :=
  ScalarMatrixRules.map_image (select_has D Sum.inl) hr

theorem old (hr : D.has R) (n : ℕ) : D.has (paths R n) := by
  induction n with
  | zero => exact D.pull first (start_old hr)
  | succ n ih => exact D.cap (D.pull prev ih) (D.pull (edge n) hr)

theorem first_bound (hr : (ambient S).alg.has R) : rank (paths R 0) ≤ rank (start R) := by
  have hp := old hr 0
  have h : rank (paths R 0) = rank (select first '' paths R 0) := by
    apply select_rank (ranks S) hp
    intro v _ he
    funext ⟨i,j⟩
    have e : i = 0 := Fin.ext (by omega)
    rw [e]
    exact congrFun he j
  exact h.trans_le (mono (ranks S)
    (image_has (select_has (ambient S).alg first) hp) (start_old hr) (image_subset_iff.mpr
      fun _ hx => hx))

def VerticalIn (R : Set (J ⊕ J → Space S)) (Z : Set (J → Space S)) : Prop :=
  ∀ v ∈ R, v ∘ Sum.inl = 0 → v ∘ Sum.inr ∈ Z

theorem cost (hr : (ambient S).alg.has R) (hz : (ambient S).alg.has Z)
    (det : VerticalIn R Z) (n : ℕ) :
    rank (paths R n) ≤ rank (start R) + (n : ℝ) * rank Z := by
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_mul,add_zero] using first_bound hr
  | succ n ih =>
    have hp := old hr (n+1)
    have sel := select_has (ambient S).alg (prev (J := J) (n := n+1))
    have le : rank (select prev '' paths R (n+1)) ≤ rank (paths R n) :=
      mono (ranks S) (image_has sel hp) (old hr n) (image_subset_iff.mpr (fun _ h => h.1))
    have vert : rank (part (select prev) (paths R (n+1))) ≤ rank Z := by
      have ht := part_has sel hp
      have eq := select_rank (ranks S) ht last (fun _ h e => split h.2 e)
      refine eq.trans_le (mono (ranks S) (image_has (select_has (ambient S).alg last) ht) hz ?_)
      rintro _ ⟨v,hv,rfl⟩
      exact det (select (edge n) v) hv.1.2 (funext fun j => congrFun hv.2 (Fin.last n,j))
    have eq : rank (paths R (n+1)) = rank (select prev '' paths R (n+1)) +
        rank (part (select prev) (paths R (n+1))) := nullity (ranks S) sel hp
    rw [eq,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact add_le_add (le.trans ih) vert

#print axioms old
#print axioms first_bound
#print axioms cost

end Graviterra.ScalarIteration
end

end ScalarPaths

section ScalarSlope

/-!
# Graviterra — finite column bounds control agreement on every relation

An agreement input for X yields a whole path of iterates in the old
relation. The vertical rank can be charged once per transition. This
gives a finite length bound with an exact domain correction.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {n : ℕ} {J : Type} [Fintype J]
  {R : Set (J ⊕ J → Space S)} {Z : Set (J → Space S)}
  {X : Space S →+ Space S}

def column (X : Space S →+ Space S) (v : J → Space S) (n : ℕ) (p : Index n J) :=
  X^[p.1.val] (v p.2)

def agreement (R : Set (J ⊕ J → Space S)) (X : Space S →+ Space S) :=
  select Sum.inl '' part (residual Sum.inl Sum.inr X) R

omit [Fintype J] in
theorem mem_agreement {v : J → Space S} :
    v ∈ agreement R X ↔ Sum.elim v (X ∘ v) ∈ R := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    have e : Sum.elim (select Sum.inl w) (X ∘ select Sum.inl w) = w := by
      funext p
      cases p with
      | inl => rfl
      | inr j => exact ((res_zero _ _ _ _).mp hw.2 j).symm
    rw [e]
    exact hw.1
  exact fun h => ⟨_,⟨h,(res_zero _ _ _ _).mpr fun _ => rfl⟩,rfl⟩

theorem agreement_has (hr : (ambient S).alg.has R)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : (ambient S).alg.has (agreement R X) :=
  image_has (select_has (ambient S).alg Sum.inl)
    (part_has (graph_residual Sum.inl Sum.inr hx) hr)

theorem travels (hr : D.has R) (keep : Preserves D X)
    {v : J → Space S} (h : v ∈ agreement R X) (n : ℕ) : column X v n ∈ list X (paths R n) := by
  have step (m : ℕ) : X^[m] ∘ Sum.elim v (X ∘ v) ∈ R := by
    induction m with
    | zero => exact mem_agreement.mp h
    | succ m ih =>
      rw [iterate_succ']
      exact keep hr _ ih
  constructor
  · induction n with
    | zero => exact ⟨_,mem_agreement.mp h,rfl⟩
    | succ n ih =>
      refine ⟨ih,?_⟩
      have e : select (edge n) (column X v (n+1)) = X^[n] ∘ Sum.elim v (X ∘ v) := by
        funext p
        cases p with
        | inl => rfl
        | inr => rfl
      rw [Set.mem_preimage,e]
      exact step n
  apply (res_zero _ _ _ _).mpr
  intro p
  exact iterate_succ_apply' X p.1.val (v p.2)

theorem finite_bound (hd : InAmbient (ambient S) D) (hr : D.has R)
    (hz : D.has Z) (det : VerticalIn R Z)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
    (h : Density D X n) :
    ((n : ℝ)+1) * rank (agreement R X) ≤ rank (start R) + (n : ℝ) * rank Z := by
  have hp := old hr n
  have hl := labeled hx (hd hp)
  have e : agreement R X ⊆ select first '' list X (paths R n) :=
    fun _ hv => ⟨_,travels hr keep hv n,rfl⟩
  have m := mono (ranks S) (agreement_has (hd hr) hx)
    (image_has (select_has (ambient S).alg first) hl) e
  have e' : rank (list X (paths R n)) = rank (select first '' list X (paths R n)) := by
    apply select_rank (ranks S) hl
    intro w hw he
    funext ⟨i,j⟩
    induction i using Fin.induction with
    | zero => exact congrFun he j
    | succ i ih =>
      exact ((res_zero _ _ _ _).mp hw.2 (i,j)).trans ((congrArg X ih).trans X.map_zero)
  exact (mul_le_mul_of_nonneg_left (m.trans_eq e'.symm)
    (show 0 ≤ (n : ℝ)+1 by positivity)).trans ((h hp).trans (cost (hd hr) (hd hz) det n))

#print axioms mem_agreement
#print axioms agreement_has
#print axioms travels
#print axioms finite_bound

end Graviterra.ScalarIteration
end

end ScalarSlope

section ScalarColumnWindow

/-!
# Graviterra — extending an old window by one entry

Impose the same old relation on both consecutive windows. Any true
trajectory in the original window extends. The rank needed for the
last entry can only decrease.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ} {P : Set (Index n J → Space S)}

def window (P : Set (Index n J → Space S)) : Set (Index (n+1) J → Space S) :=
  (select prev ⁻¹' P) ∩ (select next ⁻¹' P)

def fibre (P : Set (Index n J → Space S)) := part (select prev) P

theorem old_window (hp : D.has P) : D.has (window P) :=
  D.cap (D.pull prev hp) (D.pull next hp)

theorem fibre_has (hp : (ambient S).alg.has P) : (ambient S).alg.has (fibre P) :=
  part_has (select_has (ambient S).alg prev) hp

theorem terminal_rank (hp : (ambient S).alg.has P) :
    rank (fibre P) = rank (select last '' fibre P) := by
  apply select_rank (ranks S) (fibre_has hp)
  intro v hv h
  funext ⟨i,j⟩
  induction i using Fin.lastCases with
  | last => exact congrFun h j
  | cast k => exact congrFun hv.2 (k,j)

theorem smaller_fibre (hp : (ambient S).alg.has P) :
    rank (fibre (window P)) ≤ rank (fibre P) := by
  rw [terminal_rank (old_window hp),terminal_rank hp]
  apply mono (ranks S)
    (image_has (select_has (ambient S).alg last) (fibre_has (old_window hp)))
    (image_has (select_has (ambient S).alg last) (fibre_has hp))
  rintro _ ⟨w,hw,rfl⟩
  refine ⟨select next w,⟨hw.1.2,?_⟩,rfl⟩
  exact funext fun p => congrFun hw.2 (p.1.succ,p.2)

theorem window_budget (hp : (ambient S).alg.has P) :
    rank (window P) ≤ rank P + rank (fibre (window P)) := by
  have f := select_has (ambient S).alg (prev (J := J) (n := n+1))
  exact (nullity (ranks S) f (old_window hp)).trans_le (add_le_add
    (mono (ranks S) (image_has f (old_window hp)) hp (image_subset_iff.mpr (fun _ h => h.1)))
    le_rfl)

omit [Fintype J] in
theorem as_column {v : Index n J → Space S} (h : v ∈ list X P) :
    column X (select first v) n = v := by
  funext ⟨i,j⟩
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    exact (iterate_succ_apply' X i.val (v (0,j))).trans
      ((congrArg X ih).trans ((res_zero _ _ _ _).mp h.2 (i,j)).symm)

theorem extend_list (hp : D.has P) (keep : Preserves D X) :
    list X P ⊆ select prev '' list X (window P) := by
  intro v hv
  let w := column X (select first v) (n+1)
  have e : select prev w = v := as_column hv
  have right : select next w = X ∘ v := by
    funext p
    exact (iterate_succ_apply' X p.1.val _).trans (congrArg X (congrFun e p))
  refine ⟨w,⟨⟨?_,?_⟩,?_⟩,e⟩
  · rw [mem_preimage,e]
    exact hv.1
  · rw [mem_preimage,right]
    exact keep hp _ hv.1
  exact (res_zero _ _ _ _).mpr (fun p => iterate_succ_apply' X p.1.val _)

theorem more_lists (hd : InAmbient (ambient S) D) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : D.has P) (keep : Preserves D X) :
    rank (list X P) ≤ rank (list X (window P)) := by
  have f := select_has (ambient S).alg (prev (J := J) (n := n+1))
  have w := labeled hx (hd (old_window hp))
  have eq : rank (list X (window P)) = rank (select prev '' list X (window P)) := by
    apply select_rank (ranks S) w
    intro v hv h
    apply split h
    exact funext fun j => ((res_zero _ _ _ _).mp hv.2 (Fin.last n,j)).trans
      ((congrArg X (congrFun h (Fin.last n,j))).trans X.map_zero)
  rw [eq]
  exact mono (ranks S) (labeled hx (hd hp)) (image_has f w) (extend_list hp keep)

#print axioms smaller_fibre
#print axioms window_budget
#print axioms as_column
#print axioms more_lists

end Graviterra.ScalarIteration
end

end ScalarColumnWindow

section ScalarRealHistory

/-!
# Graviterra — least old relations containing specified histories

Fix a set of possible initial data. At each length take the least old
relation containing their trajectories. Each prefix is exactly the
previous relation. The shifted projection lies inside that same
relation because X preserves all old predicates.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable Reconstruction
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {K : Set (J → Space S)} {n : ℕ}

def envelope (D : Old (Space S)) (X : Space S →+ Space S) (K : Set (J → Space S)) (n : ℕ) :=
  meetsOf D ((fun v => column X v n) '' K)

omit [Fintype J] in
theorem contains {x : J → Space S} (h : x ∈ K) :
    column X x n ∈ envelope D X K n :=
  fun _ _ sub => sub ⟨x,h,rfl⟩

omit [Fintype J] in
theorem minimal {P : Set (Index n J → Space S)} (hp : D.has P)
    (h : ∀ x ∈ K, column X x n ∈ P) : envelope D X K n ⊆ P :=
  fun _ e => e P hp (image_subset_iff.mpr h)

theorem rank_supported (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hk : (ambient S).alg.has K) {P : Set (Index n J → Space S)}
    (hp : (ambient S).alg.has P) (h : ∀ x ∈ K, column X x n ∈ P) :
    rank K ≤ rank (list X P) := by
  have a := labeled hx hp
  have b := select_has (ambient S).alg (first (n := n) (J := J))
  have c : K ⊆ select first '' list X P := by
    intro x g
    exact ⟨_,⟨h x g,(res_zero _ _ _ _).mpr fun p => iterate_succ_apply' X p.1.val _⟩,rfl⟩
  exact (mono (ranks S) hk (image_has b a) c).trans (by
    have z : rank (list X P) = rank (select first '' list X P) +
        rank (part (select first) (list X P)) := nullity (ranks S) b a
    exact (le_add_of_nonneg_right (nonneg (ranks S) (part_has b a))).trans_eq z.symm)

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (keep : Preserves D X)
include hd cl

theorem old (K : Set (J → Space S)) (X : Space S →+ Space S) (n : ℕ) :
    D.has (envelope D X K n) := least hd cl _

theorem truncate : select prev '' envelope D X K (n+1) = envelope D X K n := by
  have h := old hd cl K X
  apply Subset.antisymm
  · exact image_subset_iff.mpr (minimal (D.pull prev (h n)) fun _ e => contains e)
  apply minimal (ScalarMatrixRules.map_image (select_has D prev) (h _))
  exact fun _ e => ⟨_,contains e,rfl⟩

include keep
theorem suffix : select next '' envelope D X K (n+1) ⊆ envelope D X K n := by
  refine image_subset_iff.mpr (minimal (D.pull next (old hd cl K X n)) ?_)
  intro x h
  have e : select next (column X x (n+1)) = X ∘ column X x n :=
    funext fun p => iterate_succ_apply' X p.1.val _
  rw [mem_preimage,e]
  exact keep (old hd cl K X n) _ (contains h)

theorem narrower :
    rank (fibre (envelope D X K (n+1))) ≤ rank (fibre (envelope D X K n)) := by
  have a := old hd cl K X
  refine le_trans ?_ (smaller_fibre (hd (a n)))
  apply mono (ranks S) (fibre_has (hd (a _))) (fibre_has (hd (old_window (a n))))
  intro v hv
  refine ⟨⟨?_,suffix hd cl keep ⟨v,hv.1,rfl⟩⟩,hv.2⟩
  change select prev v ∈ envelope D X K n
  rw [← truncate hd cl]
  exact ⟨_,hv.1,rfl⟩

#print axioms contains
#print axioms minimal
#print axioms rank_supported
#print axioms truncate
#print axioms suffix
#print axioms narrower

end Graviterra.ScalarIteration.History
end

end ScalarRealHistory

section ScalarRealLines

/-!
# Graviterra — the cost of an additional observation decreases

The rank of the smallest old history is concave in the integer length.
Consequently each affine extension of one step of the net gain is a
lower bound for the gain at every integer.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable

theorem tangent {b f : ℕ → ℝ} (step : ∀ n, b (n+1) = b n + f (n+1))
    (decr : Antitone f) (n k : ℕ) : b k ≤ b n + ((k:ℝ)-n)*f (n+1) := by
  rcases le_total n k with h|h
  · induction k, h using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      rw [step k,Nat.cast_succ]
      linarith only [ih,decr (Nat.succ_le_succ h)]
  have a (m : ℕ) (lo : k ≤ m) (hi : m ≤ n) : b k ≤ b m + ((k:ℝ)-m)*f (n+1) := by
    induction m, lo using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [step m,Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le hi),decr (Nat.le_succ_of_le hi)]
  exact a n h le_rfl

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {K : Set (J → Space S)}

def cost (D : Old (Space S)) (X : Space S →+ Space S) (K : Set (J → Space S)) (n : ℕ) :=
  rank (envelope D X K n)

def marginal (D : Old (Space S)) (X : Space S →+ Space S) (K : Set (J → Space S)) (n : ℕ) :=
  rank (fibre (envelope D X K n))

def line (D : Old (Space S)) (X : Space S →+ Space S) (K : Set (J → Space S)) (n : ℕ) (q : ℝ) :=
  q * rank K - (cost D X K n + (q-((n:ℝ)+1))*marginal D X K (n+1))

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (keep : Preserves D X) (hk : (ambient S).alg.has K)
include hd cl

theorem step (n : ℕ) :
    cost D X K (n+1) = cost D X K n + marginal D X K (n+1) := by
  have e : rank (envelope D X K (n+1)) = rank (select prev '' envelope D X K (n+1)) +
      rank (fibre (envelope D X K (n+1))) :=
    nullity (ranks S) (select_has (ambient S).alg prev) (hd (old hd cl _ _ _))
  rw [truncate hd cl] at e
  exact e

include hk in
theorem zero_cost : rank K ≤ cost D X K 0 := by
  have i : K ⊆ select first '' envelope D X K 0 :=
    fun x h => ⟨_,contains h,rfl⟩
  have p := hd (old hd cl K X 0)
  have f := select_has (ambient S).alg (first (n := 0) (J := J))
  have e : rank (envelope D X K 0) = rank (select first '' envelope D X K 0) +
      rank (part (select first) (envelope D X K 0)) := nullity (ranks S) f p
  exact (mono (ranks S) hk (image_has f p) i).trans
    ((le_add_of_nonneg_right (nonneg (ranks S) (part_has f p))).trans_eq e.symm)

include keep
theorem upper (n k : ℕ) :
    cost D X K k ≤ cost D X K n + ((k:ℝ)-n)*marginal D X K (n+1) :=
  tangent (step hd cl) (antitone_nat_of_succ_le fun _ => narrower hd cl keep) n k

include hk in
theorem at_one (n : ℕ) : line D X K n 1 ≤ 0 := by
  have a := upper (K := K) hd cl keep n 0
  rw [Nat.cast_zero] at a
  rw [line]
  linarith only [a,zero_cost (X := X) hd cl hk]

omit hd cl keep [Fintype J] in
theorem difference (n : ℕ) (x y : ℝ) :
    line D X K n y - line D X K n x = (y-x)*(rank K-marginal D X K (n+1)) := by
  unfold line
  ring

#print axioms tangent
#print axioms step
#print axioms zero_cost
#print axioms upper
#print axioms at_one
#print axioms difference

end Graviterra.ScalarIteration.History
end

end ScalarRealLines

section ScalarRealCurve

/-!
# Graviterra — the real-length defect curve

Take the upper envelope of the nondecreasing affine pieces supplied
by all single-input histories, together with zero. We will identify
this convex function exactly with the measured fractional tests.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History
open Set Function Hat ScalarTerms ScalarTable

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {K : Set (Unit → Space S)} {n : ℕ} {p : ℝ → ℝ}

def admissible (D : Old (Space S)) (X : Space S →+ Space S) (p : ℝ → ℝ) :=
  p = 0 ∨ ∃ (K : Set (Unit → Space S)) (n : ℕ), (ambient S).alg.has K ∧
    marginal D X K (n+1) ≤ rank K ∧ p = line D X K n

def curve (D : Old (Space S)) (X : Space S →+ Space S) (q : ℝ) : ℝ :=
  sSup {v | ∃ p, admissible D X p ∧ p q = v}

theorem below {q r : ℝ} (h : ∀ p, admissible D X p → p q ≤ r) : curve D X q ≤ r :=
  csSup_le ⟨0,0,.inl rfl,rfl⟩ (by rintro _ ⟨p,hp,rfl⟩; exact h p hp)

theorem affine (hp : admissible D X p) (x y a b : ℝ) (e : a+b = 1) :
    p (a*x+b*y) = a*p x+b*p y := by
  rcases hp with rfl|⟨K,n,_,_,rfl⟩
  · simp
  rw [show b = 1-a by linarith only [e]]
  unfold line
  ring

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (keep : Preserves D X)
include hd cl

theorem gradient (hp : admissible D X p) (x y : ℝ) (h : x ≤ y) :
    p x ≤ p y ∧ p y - p x ≤ y - x := by
  rcases hp with rfl|⟨K,n,hk,le,rfl⟩
  · simpa using h
  have m : 0 ≤ marginal D X K (n+1) :=
    nonneg (ranks S) (fibre_has (hd (old hd cl _ _ _)))
  have a : rank K ≤ 1 := by simpa using! bound (ranks S) hk
  rw [← sub_nonneg (a := line D X K n y),difference]
  exact ⟨mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr le),
    mul_le_of_le_one_right (sub_nonneg.mpr h) (by linarith only [a,m])⟩

include keep
theorem low (hp : admissible D X p) : p 1 ≤ 0 := by
  rcases hp with rfl|⟨K,n,hk,_,rfl⟩
  · exact le_rfl
  exact at_one hd cl keep hk _

theorem included (hp : admissible D X p) (q : ℝ) : p q ≤ curve D X q := by
  refine le_csSup ⟨max (q-1) 0,?_⟩ ⟨p,hp,rfl⟩
  rintro _ ⟨f,hf,rfl⟩
  rcases le_total q 1 with h|h
  · exact (gradient hd cl hf q 1 h).1.trans ((low hd cl keep hf).trans (le_max_right _ _))
  exact le_trans (by linarith only [low hd cl keep hf,(gradient hd cl hf 1 q h).2] :
    f q ≤ q-1) (le_max_left _ _)

theorem curve_nonneg (q : ℝ) : 0 ≤ curve D X q :=
  included hd cl keep (p := 0) (.inl rfl) q

theorem monotone : Monotone (curve D X) := by
  intro x y h
  exact below fun _ hp => (gradient hd cl hp _ _ h).1.trans (included hd cl keep hp _)

theorem vanish (x : ℝ) (h : x ≤ 1) : curve D X x = 0 :=
  le_antisymm ((monotone hd cl keep h).trans (below fun _ hp => low hd cl keep hp))
    (curve_nonneg hd cl keep _)

theorem lip (x y : ℝ) (h : x ≤ y) : curve D X y - curve D X x ≤ y-x := by
  apply sub_le_iff_le_add.mpr
  apply below
  intro p hp
  exact (sub_le_iff_le_add.mp (gradient hd cl hp _ _ h).2).trans
    (add_le_add le_rfl (included hd cl keep hp _))

theorem curve_convex : ConvexOn ℝ univ (curve D X) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb e
  simp only [smul_eq_mul]
  apply below
  intro p hp
  rw [affine hp _ _ _ _ e]
  exact add_le_add (mul_le_mul_of_nonneg_left (included hd cl keep hp x) ha)
    (mul_le_mul_of_nonneg_left (included hd cl keep hp y) hb)

theorem minorant (hk : (ambient S).alg.has K) (n : ℕ) {q : ℝ} (h : 1 ≤ q) :
    line D X K n q ≤ curve D X q := by
  rcases le_total (marginal D X K (n+1)) (rank K) with a|a
  · exact included hd cl keep (.inr ⟨K,n,hk,a,rfl⟩) q
  have e := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr a)
  rw [← difference] at e
  exact (sub_nonpos.mp e).trans ((at_one hd cl keep hk n).trans (curve_nonneg hd cl keep _))

#print axioms affine
#print axioms gradient
#print axioms included
#print axioms monotone
#print axioms vanish
#print axioms lip
#print axioms curve_convex
#print axioms minorant

end Graviterra.ScalarIteration.History
end

end ScalarRealCurve

section ScalarColumnLaw

/-!
# Graviterra — a discrete probability law on degrees

An index k denotes degree k+1. The separate point at infinity accounts
for all missing finite mass. The transform at n is the mean positive
part of length n+1 minus degree. Discrete second differences invert it.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Finset Filter Topology

@[ext] structure DegreeLaw where
  mass : ℕ → ℝ
  infinity : ℝ
  finite_nonneg : ∀ k, 0 ≤ mass k
  infinity_nonneg : 0 ≤ infinity
  total : HasSum mass (1-infinity)

namespace DegreeLaw

def transform (p : DegreeLaw) (n : ℕ) :=
  ∑ k ∈ range n, ((n:ℝ)-(k:ℝ)) * p.mass k

def cdf (p : DegreeLaw) (n : ℕ) := ∑ k ∈ range (n+1), p.mass k

@[simp] theorem initial (p : DegreeLaw) : p.transform 0 = 0 := by simp [transform]

theorem step (p : DegreeLaw) (n : ℕ) :
    p.transform (n+1) - p.transform n = p.cdf n := by
  unfold transform cdf
  rw [sum_range_succ,sum_range_succ p.mass,Nat.cast_succ]
  have a (k : ℕ) : ((n:ℝ)+1-(k:ℝ)) * p.mass k =
      ((n:ℝ)-(k:ℝ)) * p.mass k + p.mass k := by
    rw [add_sub_right_comm,add_mul,one_mul]
  simp only [a,sum_add_distrib,sub_self,zero_mul,zero_add]
  abel

theorem mass_zero (p : DegreeLaw) : p.mass 0 = p.transform 1 := by
  simpa [cdf] using (step p 0).symm

theorem mass_succ (p : DegreeLaw) (k : ℕ) :
    p.mass (k+1) = (p.transform (k+2) - p.transform (k+1)) -
      (p.transform (k+1) - p.transform k) := by
  rw [step,step,cdf,cdf,sum_range_succ]
  abel

theorem injective : Function.Injective transform := by
  intro p q e
  have h : p.mass = q.mass := by
    funext k
    cases k with
    | zero => rw [mass_zero,mass_zero,e]
    | succ k => rw [mass_succ,mass_succ,e]
  have eq := p.total
  rw [h] at eq
  exact DegreeLaw.ext h (sub_right_inj.mp (eq.unique q.total))

def differences (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | k+1 => a (k+1) - a k

theorem cumulate (a : ℕ → ℝ) (n : ℕ) : ∑ k ∈ range (n+1), differences a k = a n := by
  induction n with
  | zero => simp [differences]
  | succ n ih => rw [sum_range_succ,ih,differences]; abel

variable (a : ℕ → ℝ) (pos : ∀ n, 0 ≤ a n) (inc : Monotone a) (bound : ∀ n, a n ≤ 1)
include pos inc
theorem positive (n : ℕ) : 0 ≤ differences a n := by
  cases n with
  | zero => exact pos 0
  | succ k => exact sub_nonneg.mpr (inc (Nat.le_succ k))

include bound
theorem summation : HasSum (differences a) (⨆ n, a n) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (positive a pos inc) _).mpr
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [cumulate]
  exact tendsto_atTop_ciSup inc ⟨1, by rintro _ ⟨n,rfl⟩; exact bound n⟩

def ofSlopes : DegreeLaw where
  mass := differences a
  infinity := 1 - ⨆ n, a n
  finite_nonneg := positive a pos inc
  infinity_nonneg := sub_nonneg.mpr (ciSup_le bound)
  total := by rw [sub_sub_cancel]; exact summation a pos inc bound

theorem recover (f : ℕ → ℝ) (start : f 0 = 0) (df : ∀ n, f (n+1) - f n = a n) :
    (ofSlopes a pos inc bound).transform = f := by
  funext n
  induction n with
  | zero => rw [initial,start]
  | succ n ih =>
    have h := step (ofSlopes a pos inc bound) n
    rw [ih] at h
    exact sub_left_inj.mp (h.trans ((cumulate a n).trans (df n).symm))

#print axioms step
#print axioms injective
#print axioms summation
#print axioms recover

end DegreeLaw
end Graviterra.ScalarIteration
end

end ScalarColumnLaw

section ScalarColumnFailure

/-!
# Graviterra — one old quotient defeats every sufficiently long column

An agreement outside the zero class gives a strict rank excess after
adding the two copies of the zero class. Every long enough path in that
same relation violates the proposed column bound. The length estimate
uses only the three ranks of the agreement, domain and zero class.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)} {X : Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd l hx keep

theorem witness (h : ¬ Avoids D X) :
    ∃ (J : Type) (_ : Fintype J) (R : Set (J ⊕ J → Space S)) (Z : Set (J → Space S)),
      D.has R ∧ D.has Z ∧ VerticalIn R Z ∧ rank Z < rank (agreement R X) := by
  unfold Avoids at h
  push Not at h
  obtain ⟨I,J,_,inst,P,Z,hp,hz,i,o,det,v,hv,he,bad⟩ := h
  let f := select (V := Space S) (Sum.elim i o)
  let R := plus (f '' P) (rect Z Z)
  have hr : D.has R := ScalarMatrixRules.sum l
    (ScalarMatrixRules.map_image (select_has D _) hp)
    (D.cap (D.pull Sum.inl hz) (D.pull Sum.inr hz))
  have z := (ambient S).zero (hd hz)
  have sub : Z ⊆ agreement R X := by
    intro u hu
    apply mem_agreement.mpr
    exact ⟨0,⟨0,(ambient S).zero (hd hp),f.map_zero⟩,Sum.elim u (X ∘ u),⟨hu,keep hz u hu⟩,zero_add _⟩
  have mem : select i v ∈ agreement R X := by
    have hfv : f v ∈ R := ⟨_,⟨v,hv,rfl⟩,0,⟨z,z⟩,add_zero _⟩
    exact ⟨f v,⟨hfv,(res_zero _ _ _ _).mpr (fun j => congrFun he j)⟩,rfl⟩
  refine ⟨J,inst,R,Z,hr,hz,?_,(ranks S).strict (hd hz) (agreement_has (hd hr) hx)
    sub (fun e => bad (e.symm.subset mem))⟩
  rintro _ ⟨_,⟨x,hx',rfl⟩,y,hy,rfl⟩ e
  have input : select i x ∈ Z := by
    have h' : select i x + y ∘ Sum.inl = 0 := e
    have ih : select i x + y ∘ Sum.inl ∈ Z := h'.symm ▸ z
    simpa only [add_sub_cancel_right] using (ambient S).diff (hd hz) ih hy.1
  show select o x + y ∘ Sum.inr ∈ Z
  simpa only [zero_sub,sub_neg_eq_add] using (ambient S).diff (hd hz)
    (det x hx' input) ((ambient S).diff (hd hz) z hy.2)

theorem failure (h : ¬ Avoids D X) :
    ∃ (J : Type) (_ : Fintype J) (R : Set (J ⊕ J → Space S)) (Z : Set (J → Space S)),
      D.has R ∧ D.has Z ∧ VerticalIn R Z ∧ rank Z < rank (agreement R X) ∧
      ∀ n : ℕ, (rank (start R) - rank Z) / (rank (agreement R X) - rank Z) < (n : ℝ)+1 →
        ¬ Density D X n := by
  obtain ⟨J,inst,R,Z,hr,hz,det,lt⟩ := witness hd l hx keep h
  refine ⟨J,inst,R,Z,hr,hz,det,lt,?_⟩
  intro n hn den
  have b := finite_bound hd hr hz det hx keep den
  have m := (div_lt_iff₀ (sub_pos.mpr lt)).mp hn
  linarith only [b,m]

theorem eventually_fails (h : ¬ Avoids D X) : ∃ N, ∀ n ≥ N, ¬ Density D X n := by
  obtain ⟨J,inst,R,Z,_,_,_,_,f⟩ := failure hd l hx keep h
  obtain ⟨N,hN⟩ := exists_nat_gt ((rank (start R) - rank Z) /
    (rank (agreement R X) - rank Z))
  refine ⟨N,fun n hn => f n (hN.trans ?_)⟩
  exact lt_add_of_le_of_pos (Nat.cast_le.mpr hn) zero_lt_one

#print axioms witness
#print axioms failure
#print axioms eventually_fails

end Graviterra.ScalarIteration
end

end ScalarColumnFailure

section ScalarColumnExact

/-!
# Graviterra — one-step comparisons and arbitrarily long columns are equivalent

These arguments have no shear or field-action hypotheses. They hold for
any arithmetic operator preserving a closed rational diagram. The desired
column inequality at an unbounded set of lengths forces it at every length.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
include hd cl

theorem vertical (a : Admissible D X) : Vertical D X := by
  intro I J _ _ P hp i o
  obtain ⟨Z,hz,h⟩ := kernel_formula i o hd cl hp
  rw [h X a]
  let W := restrictInput P i Z
  have hw : (ambient S).alg.has W := hd (restrict_has i hp hz)
  have f := select_has (ambient S).alg i
  have le : rank (select i '' W) ≤ rank Z :=
    mono (ranks S) (image_has f hw) (hd hz) (image_subset_iff.mpr (fun _ hx => hx.2))
  have eq : rank W = rank (select i '' W) + rank (part (select i) W) := nullity (ranks S) f hw
  have m : rank (part (select i) W) ≤ rank (part (select i) P) :=
    mono (ranks S) (part_has f hw) (part_has f (hd hp)) (fun _ hv => ⟨hv.1.1,hv.2⟩)
  exact sub_le_iff_le_add'.mpr (eq.trans_le (add_le_add le m))

variable [Module ℚ (Space S)] (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include l hx keep

theorem unbounded_iff : (∀ N, ∃ n ≥ N, Density D X n) ↔ Avoids D X := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨N,f⟩ := eventually_fails hd l hx keep hn
    obtain ⟨n,le,d⟩ := h N
    exact f n le d
  intro a N
  exact ⟨N,le_rfl,density hd hx (vertical hd cl ⟨hx,keep,a⟩) N⟩

theorem all_iff : (∀ n, Density D X n) ↔ Avoids D X :=
  ⟨fun h => (unbounded_iff hd cl l hx keep).mp (fun n => ⟨n,le_rfl,h n⟩),
    fun a => density hd hx (vertical hd cl ⟨hx,keep,a⟩)⟩

theorem vertical_iff : Vertical D X ↔ Avoids D X :=
  ⟨fun h => (all_iff hd cl l hx keep).mp (density hd hx h),
    fun a => vertical hd cl ⟨hx,keep,a⟩⟩

#print axioms vertical
#print axioms unbounded_iff
#print axioms all_iff
#print axioms vertical_iff

end Graviterra.ScalarIteration
end

end ScalarColumnExact

section ScalarColumnThreshold

/-!
# Graviterra — an exact cutoff in the lengths of admissible columns

Failure at one length yields a failing relation with a small last fibre.
Repeating its window gives failures at every longer length. For a closed
diagram the cutoff is infinite precisely for the avoiding actions.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {m n : ℕ} (hd : InAmbient (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

def Shortfall (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (P : Set (Index n J → Space S)), D.has P ∧
    rank P < ((n : ℝ)+1) * rank (list X P) ∧ rank (fibre P) < rank (list X P)

theorem Shortfall.fails (h : Shortfall D X n) : ¬ Density D X n := by
  obtain ⟨_,_,_,hp,l,_⟩ := h
  exact fun d => l.not_ge (d hp)

include hd hx
theorem one : Density D X 0 := by
  intro J _ P hp
  rw [Nat.cast_zero,zero_add,one_mul]
  exact mono (ranks S) (labeled hx (hd hp)) (hd hp) (fun _ h => h.1)

include keep
theorem propagate (h : Shortfall D X n) : Shortfall D X (n+1) := by
  obtain ⟨J,j,P,hp,f,g⟩ := h
  have a := more_lists hd hx hp keep
  have b := (smaller_fibre (hd hp)).trans_lt g
  refine ⟨J,j,_,old_window hp,?_,b.trans_le a⟩
  have r := (window_budget (hd hp)).trans_lt (add_lt_add f b)
  rw [Nat.cast_succ,add_mul,one_mul]
  exact r.trans_le (add_le_add (mul_le_mul_of_nonneg_left a (by positivity)) a)

theorem shortfall (h : ¬ Density D X n) : Shortfall D X n := by
  induction n with
  | zero => exact (h (one hd hx)).elim
  | succ n ih =>
    by_cases d : Density D X n
    · unfold Density at h
      push Not at h
      obtain ⟨J,j,P,hp,f⟩ := h
      refine ⟨J,j,P,hp,f,?_⟩
      have lo := (mul_le_mul_of_nonneg_left (prefix_rank hx (hd hp))
        (show 0 ≤ (n : ℝ)+1 by positivity)).trans
        (d (ScalarMatrixRules.map_image (select_has D prev) hp))
      have eq : rank P = rank (select prev '' P) + rank (fibre P) :=
        nullity (ranks S) (select_has (ambient S).alg prev) (hd hp)
      rw [Nat.cast_succ,add_mul,one_mul] at f
      by_contra! ne
      exact f.not_ge ((add_le_add lo ne).trans_eq eq.symm)
    exact propagate hd hx keep (ih d)

theorem monotone_failure (h : ¬ Density D X n) (le : n ≤ m) : ¬ Density D X m := by
  induction m, le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact (propagate hd hx keep (shortfall hd hx keep ih)).fails

theorem downward (d : Density D X m) (le : n ≤ m) : Density D X n := by
  by_contra h
  exact monotone_failure hd hx keep h le d

theorem cutoff (h : ∃ n, ¬ Density D X n) : ∃! d : ℕ, 0 < d ∧
    ∀ n, Density D X n ↔ n < d := by
  classical
  let d := Nat.find h
  have b : ¬ Density D X d := Nat.find_spec h
  have e (n : ℕ) : Density D X n ↔ n < d :=
    ⟨fun a => lt_of_not_ge fun l => b (downward hd hx keep a l),
      fun l => by by_contra hn; exact Nat.find_min h l hn⟩
  refine ⟨d,⟨(e 0).mp (one hd hx),e⟩,?_⟩
  intro m hm
  exact le_antisymm (le_of_not_gt fun l => b ((hm.2 d).mpr l))
    (le_of_not_gt fun l => (lt_irrefl m) ((hm.2 m).mp ((e m).mpr l)))

theorem dichotomy [Module ℚ (Space S)] (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) :
    Avoids D X ∨ ∃! d : ℕ, 0 < d ∧ ∀ n, Density D X n ↔ n < d := by
  rw [← all_iff hd cl l hx keep]
  exact or_iff_not_imp_left.mpr (fun h => cutoff hd hx keep (not_forall.mp h))

#print axioms propagate
#print axioms shortfall
#print axioms monotone_failure
#print axioms downward
#print axioms cutoff
#print axioms dichotomy

end Graviterra.ScalarIteration
end

end ScalarColumnThreshold

section ColumnMinimumLattice

/-!
# Graviterra — the lattice of a closed arity in the arithmetic table

The order is actual inclusion of subsets of a finite power. Closure under
finite sums and intersections and rank limits suffices for a complete
lattice. Arbitrary infima are literal intersections. Binary suprema are
literal sums. No formula for arbitrary algebraic sums is required.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set
variable {S : Hat.System} {I : Type} {P Q R : Set (I → Space S)}

def join (P Q : Set (I → Space S)) := {x | ∃ u ∈ P, ∃ v ∈ Q, u+v = x}

lemma zero (hp : Named P) : 0 ∈ P := by
  obtain ⟨A,rfl⟩ := hp
  exact hat_zero _

lemma add (hp : Named P) {u v} (hu : u ∈ P) (hv : v ∈ P) : u + v ∈ P := by
  obtain ⟨A,rfl⟩ := hp
  exact hat_add _ hu hv

lemma cap [Fintype I] (hp : Named P) (hq : Named Q) : Named (P ∩ Q) := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  exact ⟨_,hat_inf A B⟩

lemma sum (hp : Named P) (hq : Named Q) : Named (join P Q) := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  exact ⟨_,hat_sup A B⟩

structure Arity (S : Hat.System) (I : Type) where
  has : Set (I → Space S) → Prop
  named : ∀ {P}, has P → Named P
  full : has univ
  inf : ∀ {P Q}, has P → has Q → has (P ∩ Q)
  sup : ∀ {P Q}, has P → has Q → has (join P Q)
  closed : ∀ {P}, Named P → (∀ ε : ℝ, 0 < ε → ∃ Q, has Q ∧ gap P Q < ε) → has P

structure Cell (A : Arity S I) where
  val : Set (I → Space S)
  old : A.has val

variable [Fintype I]

theorem Arity.all (A : Arity S I) {J : Type} (U : J → Set (I → Space S))
    (old : ∀ i, A.has (U i)) : A.has {v | ∀ i, v ∈ U i} := by
  apply closed_meet (D := {P | A.has P}) _ U (fun j => A.named (old j))
  · classical
    intro s
    change A.has {v | ∀ i ∈ s, v ∈ U i}
    induction s using Finset.induction_on with
    | empty => simpa using A.full
    | @insert i t _ ih =>
      have e : {v | ∀ j ∈ insert i t, v ∈ U j} = U i ∩ {v | ∀ j ∈ t, v ∈ U j} := by
        ext
        simp
      rw [e]
      exact A.inf (old i) ih
  intro L h
  apply A.closed ⟨L,rfl⟩
  intro ε he
  obtain ⟨M,hm,e⟩ := h _ he
  exact ⟨_,hm,by unfold gap at *; rwa [inter_comm,add_comm]⟩

theorem modular (hp : Named P) (hq : Named Q) :
    rank (join P Q) + rank (P ∩ Q) = rank P + rank Q := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  unfold join
  simp only [← hat_sup,← hat_inf,rank_hat,dim_modular]

lemma mono (hp : Named P) (hq : Named Q) (h : P ⊆ Q) : rank P ≤ rank Q := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  rw [rank_hat,rank_hat]
  exact dim_mono_hat h

lemma nonneg (hp : Named P) : 0 ≤ rank P := by
  obtain ⟨A,rfl⟩ := hp
  rw [rank_hat]
  exact dim_nonneg _

lemma strict (hp : Named P) (hq : Named Q) (h : P ⊆ Q) (ne : P ≠ Q) : rank P < rank Q := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  rw [rank_hat,rank_hat]
  exact dim_strict h ne

namespace Cell
variable {A : Arity S I}

omit [Fintype I] in
theorem ext {x y : Cell A} (e : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance : PartialOrder (Cell A) := PartialOrder.lift Cell.val (fun _ _ => ext)

omit [Fintype I] in
theorem named (x : Cell A) : Named x.val := A.named x.old

instance : InfSet (Cell A) where
  sInf s := ⟨_,A.all (fun x : s => x.val.val) (fun x => x.val.old)⟩

instance : CompleteLattice (Cell A) :=
  completeLatticeOfInf (Cell A) fun s => by
    constructor
    · exact fun x hx _ h => h ⟨x,hx⟩
    exact fun _ le _ h x => le x.property h

theorem inf_val (x y : Cell A) : (x ⊓ y).val = x.val ∩ y.val := by
  let z : Cell A := ⟨_,A.inf x.old y.old⟩
  have eq : x ⊓ y = z := le_antisymm
    (fun _ h => ⟨(inf_le_left : x ⊓ y ≤ x) h,(inf_le_right : x ⊓ y ≤ y) h⟩)
    (le_inf (fun _ h => h.1) (fun _ h => h.2))
  exact congrArg val eq

theorem sup_val (x y : Cell A) : (x ⊔ y).val = join x.val y.val := by
  let z : Cell A := ⟨_,A.sup x.old y.old⟩
  have eq : x ⊔ y = z := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact fun u hu => ⟨u,hu,0,zero y.named,add_zero u⟩
    · exact fun u hu => ⟨0,zero x.named,u,hu,zero_add u⟩
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact add (x ⊔ y).named ((le_sup_left : x ≤ x ⊔ y) hu) ((le_sup_right : y ≤ x ⊔ y) hv)
  exact congrArg val eq

def size (x : Cell A) := rank x.val

theorem strict_size : StrictMono (size (A := A)) :=
  fun x y h => strict x.named y.named h.le (fun e => h.ne (ext e))

theorem valuation (x y : Cell A) :
    (x ⊔ y).size + (x ⊓ y).size = x.size + y.size := by
  unfold size
  rw [sup_val,inf_val]
  exact modular x.named y.named

end Cell
end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.Arity.all
#print axioms Graviterra.ColumnMinimum.Cell.instCompleteLattice
#print axioms Graviterra.ColumnMinimum.Cell.strict_size
#print axioms Graviterra.ColumnMinimum.Cell.valuation

end
end ColumnMinimumLattice

section PrimaryMinimum

/-!
# Graviterra — invariant minimizers in complete rank lattices

A continuous submodular objective need not live on a compact lattice.
Summable errors give a minimizer by tail joins. Strict rank then gives
a largest minimizer, fixed by every symmetry of the optimization problem.
This is the selection step in the restricted independent-list estimate.
-/

noncomputable section
namespace Graviterra.Primary.Minimum
open Filter Topology

variable {L : Type*} [CompleteLattice L]

/-- Only sequential continuity on the two kinds of chains is needed. -/
structure ContinuousOrder (F : L → ℝ) : Prop where
  up : ∀ u : ℕ → L, Monotone u →
    Tendsto (fun n => F (u n)) atTop (𝓝 (F (⨆ n, u n)))
  down : ∀ u : ℕ → L, Antitone u →
    Tendsto (fun n => F (u n)) atTop (𝓝 (F (⨅ n, u n)))

private def merge (u : ℕ → L) (i : ℕ) : ℕ → L
  | 0 => u i
  | j+1 => merge u i j ⊔ u (i+j+1)

private def tail (u : ℕ → L) (i : ℕ) := ⨆ j, merge u i j

private theorem merge_mono (u : ℕ → L) (i : ℕ) : Monotone (merge u i) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem le_tail (u : ℕ → L) {i k : ℕ} (h : i ≤ k) : u k ≤ tail u i := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  refine le_iSup_of_le l ?_
  cases l with
  | zero => exact le_rfl
  | succ l => exact le_sup_right

private theorem tail_anti (u : ℕ → L) : Antitone (tail u) := by
  intro i k h
  apply iSup_le
  intro j
  induction j with
  | zero => exact le_tail u h
  | succ j ih => exact sup_le ih (le_tail u (by omega))

private def eps (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
private theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
private theorem eps_strict (n : ℕ) : eps (n+1) < eps n := by
  unfold eps
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  rw [Nat.cast_succ]
  linarith

private theorem eps_zero : Tendsto eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem attained (F : L → ℝ) (hb : BddBelow (Set.range F))
    (hc : ContinuousOrder F)
    (hs : ∀ x y, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y) :
    ∃ z, ∀ x, F z ≤ F x := by
  let m := sInf (Set.range F)
  have hl (x : L) : m ≤ F x := csInf_le hb ⟨x, rfl⟩
  have approx (i : ℕ) : ∃ x, F x < m + (eps i - eps (i+1)) := by
    have h : m < m + (eps i - eps (i+1)) := by linarith [eps_strict i]
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty F) h
    exact ⟨x, hx⟩
  choose u hu using approx
  have bound (i j : ℕ) :
      F (merge u i j) ≤ m + eps i - eps (i+j+1) := by
    induction j with
    | zero =>
      change F (u i) ≤ m + eps i - eps (i+1)
      linarith [hu i]
    | succ j ih =>
      rw [merge]
      have h := hs (merge u i j) (u (i+j+1))
      have t := hl (merge u i j ⊓ u (i+j+1))
      rw [show i+(j+1)+1 = i+j+1+1 by omega]
      linarith [hu (i+j+1)]
  have ub (i : ℕ) : F (tail u i) ≤ m + eps i := by
    apply le_of_tendsto (hc.up _ (merge_mono u i))
    exact Eventually.of_forall fun j => (bound i j).trans
      (sub_le_self _ (eps_pos _).le)
  have lim := eps_zero.const_add m
  rw [add_zero] at lim
  have h := le_of_tendsto_of_tendsto (hc.down _ (tail_anti u)) lim
    (Eventually.of_forall ub)
  exact ⟨_, fun x => h.trans (hl x)⟩

theorem greatest (F r : L → ℝ) (hr : StrictMono r)
    (hb : BddBelow (Set.range F)) (hc : ContinuousOrder F)
    (hs : ∀ x y, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y) :
    ∃ z, (∀ x, F z ≤ F x) ∧ ∀ x, F x ≤ F z → x ≤ z := by
  obtain ⟨z, hz⟩ := attained F hb hc hs
  let S := {x | F x = F z}
  have sup_closed (x y : L) (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S := by
    change F x = F z at hx
    change F y = F z at hy
    change F (x ⊔ y) = F z
    linarith [hs x y, hz (x ⊓ y), hz (x ⊔ y)]
  let M := sSup (r '' S)
  have hbdd : BddAbove (r '' S) := by
    exact ⟨r ⊤, by rintro _ ⟨x, _, rfl⟩; exact hr.monotone le_top⟩
  have approx (i : ℕ) : ∃ x ∈ S, M - eps i < r x := by
    have hn : (r '' S).Nonempty := ⟨r z, z, rfl, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, ht⟩ := exists_lt_of_lt_csSup hn (sub_lt_self M (eps_pos i))
    exact ⟨x,hx,ht⟩
  choose u hu ha using approx
  let m := tail u 0
  have hin : F m = F z := by
    have hj (j : ℕ) : merge u 0 j ∈ S := by
      induction j with
      | zero => exact hu 0
      | succ j ih => exact sup_closed _ _ ih (hu _)
    exact tendsto_nhds_unique (hc.up _ (merge_mono u 0))
      (tendsto_const_nhds.congr fun j => Eq.symm (show F (merge u 0 j) = F z from hj j))
  have hrm : M ≤ r m := by
    have t := (tendsto_const_nhds (x := M)).sub eps_zero
    rw [sub_zero] at t
    exact le_of_tendsto t (Eventually.of_forall fun j =>
      (ha j).le.trans (hr.monotone (le_tail u (Nat.zero_le j))))
  refine ⟨m, fun x => hin.trans_le (hz x), ?_⟩
  intro x hx
  have hxs : x ∈ S := le_antisymm (hx.trans_eq hin) (hz x)
  have hxm : r (x ⊔ m) ≤ M := le_csSup hbdd ⟨_, sup_closed x m hxs hin, rfl⟩
  by_contra hne
  have hlt : m < x ⊔ m := lt_of_le_not_ge le_sup_right (fun h => hne (le_sup_left.trans h))
  exact (hr hlt).not_ge (hxm.trans hrm)

/-- Transfer a nonnegativity test from fixed labels to all labels. -/
theorem invariant_test {ι : Type*} (G : ι → L ≃o L) (F r : L → ℝ)
    (hr : StrictMono r) (hb : BddBelow (Set.range F)) (hc : ContinuousOrder F)
    (hs : ∀ x y, F (x ⊔ y) + F (x ⊓ y) ≤ F x + F y)
    (pres : ∀ i x, F (G i x) = F x)
    (check : ∀ x, (∀ i, G i x = x) → 0 ≤ F x) :
    ∀ x, 0 ≤ F x := by
  obtain ⟨z, hz, hmax⟩ := greatest F r hr hb hc hs
  have hfix (i : ι) : G i z = z := by
    have e := pres i ((G i).symm z)
    rw [OrderIso.apply_symm_apply] at e
    refine le_antisymm (hmax _ (pres i _).le) ?_
    simpa using (G i).monotone (hmax _ e.ge)
  exact fun x => (check z hfix).trans (hz x)

end Graviterra.Primary.Minimum

#print axioms Graviterra.Primary.Minimum.attained
#print axioms Graviterra.Primary.Minimum.greatest
#print axioms Graviterra.Primary.Minimum.invariant_test

end
end PrimaryMinimum
