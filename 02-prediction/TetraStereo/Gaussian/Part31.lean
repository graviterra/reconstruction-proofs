module

public import TetraStereo.Gaussian.Part14
public import TetraStereo.Gaussian.Part15
public import TetraStereo.Gaussian.Part17
public import TetraStereo.Gaussian.Part22

@[expose] public section

section ScalarSignalPath

/-!
# Graviterra — histories of a projected experiment

Every time slice is an old witness. Its output is a possible input,
and the next witness uses exactly that value. The readout can be any
finite selection, independent of the width of the equations.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → Space S)} (i o : J → I) (k : K → I)

def row (t : Fin (n+1)) (j : I) : Index n I := (t,j)

def run (P : Set (I → Space S)) (n : ℕ) : Set (Index n I → Space S) :=
  {v | (∀ t, select (row t) v ∈ P ∧ select o (select (row t) v) ∈ select i '' P) ∧
    ∀ t : Fin n, ∀ j : J, v (t.castSucc,o j) = v (t.succ,i j)}

def read (k : K → I) (p : Index n K) : Index n I := (p.1,k p.2)

def trace (P : Set (I → Space S)) (n : ℕ) := select (read k) '' run i o P n

theorem available (hp : D.has P) (n : ℕ) : D.has (run i o P n) := by
  have h := ScalarMatrixRules.map_image (select_has D i) hp
  have g := D.cap hp (D.pull o h)
  have u := D.all (fun t : Fin (n+1) => {v : Index n I → Space S | v ∘ row t ∈
      P ∩ {x | x ∘ o ∈ select i '' P}}) (fun t => D.pull (row t) g)
  refine D.cap u (D.all (fun t : Fin n => {v | ∀ j, v (t.castSucc,o j) = v (t.succ,i j)}) ?_)
  intro t
  apply D.all (fun j : J => {v | v (t.castSucc,o j) = v (t.succ,i j)})
  exact fun j => D.pull (fun b => if b then (t.succ,i j) else (t.castSucc,o j)) D.diag

theorem observed (hp : D.has P) (n : ℕ) : D.has (trace i o k P n) :=
  ScalarMatrixRules.map_image (select_has D (read k)) (available i o hp n)

omit [Fintype I] [Fintype J] [Fintype K] in
theorem front {v} (h : v ∈ run i o P (n+1)) : select prev v ∈ run i o P n :=
  ⟨fun t => h.1 t.castSucc,fun t => h.2 t.castSucc⟩

omit [Fintype I] [Fintype J] [Fintype K] in
theorem back {v} (h : v ∈ run i o P (n+1)) : select next v ∈ run i o P n :=
  ⟨fun t => h.1 t.succ,fun t => h.2 t.succ⟩

omit [Fintype I] [Fintype J] [Fintype K] in
theorem shorter : select prev '' trace i o k P (n+1) ⊆ trace i o k P n := by
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨_,front i o hv,rfl⟩

omit [Fintype J] in
theorem lift (hp : D.has P) (keep : Preserves D X)
    {v} (h : v ∈ part (residual i o X) P) (n : ℕ) : column X v n ∈ run i o P n := by
  have a (t : ℕ) : X^[t] ∘ v ∈ P := by
    induction t with
    | zero => exact h.1
    | succ t ih => rw [iterate_succ']; exact keep hp _ ih
  have b (j) := (res_zero _ _ _ _).mp h.2 j
  refine ⟨fun t => ⟨a t.val,_,a (t.val+1),?_⟩,?_⟩
  · funext j
    exact (iterate_succ_apply X t.val (v (i j))).trans (congrArg (X^[t.val]) (b j).symm)
  intro t j
  exact (congrArg (X^[t.val]) (b j)).trans (iterate_succ_apply X t.val _).symm

omit [Fintype J] [Fintype K] in
theorem mark (hp : D.has P) (keep : Preserves D X)
    {y} (h : y ∈ response P i o k X) (n : ℕ) : column X y n ∈ trace i o k P n := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨_,lift i o hp keep hv n,rfl⟩

#print axioms available
#print axioms observed
#print axioms front
#print axioms back
#print axioms shorter
#print axioms lift
#print axioms mark

end Graviterra.ScalarIteration.Signal
end

end ScalarSignalPath

section ScalarSignalAccounting

/-!
# Graviterra — one input charge for an entire history

The initial input range of the shorter run contains both the input
and the output of the first witness of a longer run. The residual
thus lands in that range. The same rank is subtracted from the
possible tails when the first witness vanishes.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {U : Space S →+ Space S}
  {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {P Q : Set (I → Space S)} {H : Set (J → Space S)}
  (i o : J → I)
  (hd : InAmbient (ambient S) D)
  (hu : (ambient S).alg.has (ScalarTerms.graph U)) (keep : Preserves D U)
  (hp : D.has P)

include hd hu keep hp in
theorem slice_bound (hq : D.has Q) (hh : D.has H)
    (inc : Q ⊆ P) (left : select i '' Q ⊆ H) (right : select o '' Q ⊆ H) :
    rank Q ≤ rank H + rank (part (residual i o U) P) := by
  have g := graph_residual i o hu
  have a : residual i o U '' Q ⊆ H := by
    rintro _ ⟨v,hv,rfl⟩
    exact (ambient S).diff (hd hh) (right ⟨v,hv,rfl⟩) (keep hh _ (left ⟨v,hv,rfl⟩))
  have b : part (residual i o U) Q ⊆ part (residual i o U) P :=
    fun _ h => ⟨inc h.1,h.2⟩
  exact (nullity (ranks S) g (hd hq)).trans_le (add_le_add
    (mono (ranks S) (image_has g (hd hq)) (hd hh) a)
    (mono (ranks S) (part_has g (hd hq)) (part_has g (hd hp)) b))

def input (i : J → I) (j : J) : Index n I := (0,i j)

include hd hp in
theorem tail_bound (n : ℕ) :
    rank (part (select first) (run i o P (n+1))) ≤ rank (part (select (input i)) (run i o P n)) := by
  have a := hd (available i o hp (n+1))
  have b := hd (available i o hp n)
  have z := part_has (select_has (ambient S).alg first) a
  have e := select_rank (ranks S) z next (by
    intro v hv h
    funext ⟨t,j⟩
    induction t using Fin.cases with
    | zero => exact congrFun hv.2 j
    | succ t => exact congrFun h (t,j))
  apply e.trans_le
  apply mono (ranks S) (image_has (select_has (ambient S).alg next) z)
    (part_has (select_has (ambient S).alg (input i)) b)
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨back i o hv.1,funext fun j => ((hv.1.2 0 j).symm.trans (congrFun hv.2 (o j)))⟩

include hd hu keep hp

theorem step (n : ℕ) :
    rank (run i o P (n+1)) ≤ rank (run i o P n) + rank (part (residual i o U) P) := by
  have a := available i o hp (n+1)
  have b := available i o hp n
  have f := select_has D (first (J := I) (n := n+1))
  have g := select_has D (input (n := n) i)
  have u := ScalarMatrixRules.map_image f a
  have w := ScalarMatrixRules.map_image g b
  have s := slice_bound i o hd hu keep hp u w (image_subset_iff.mpr (fun _ h => (h.1 0).1))
    (by rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩; exact ⟨_,front i o hv,rfl⟩)
    (by rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩; exact ⟨_,back i o hv,funext fun j => (hv.2 0 j).symm⟩)
  have c : rank (run i o P (n+1)) = rank (select first '' run i o P (n+1)) +
      rank (part (select first) (run i o P (n+1))) := nullity (ranks S) (hd f) (hd a)
  have d : rank (run i o P n) = rank (select (input i) '' run i o P n) +
      rank (part (select (input i)) (run i o P n)) := nullity (ranks S) (hd g) (hd b)
  rw [c,d,add_right_comm _ (rank (part (select (input i)) (run i o P n)))]
  exact add_le_add s (tail_bound i o hd hp n)

theorem total (n : ℕ) :
    rank (run i o P n) ≤ rank (select i '' P) + ((n:ℝ)+1)*rank (part (residual i o U) P) := by
  induction n with
  | zero =>
    have a := available i o hp 0
    have f := select_has D (first (J := I) (n := 0))
    have e := select_rank (ranks S) (hd a) first (by
      intro v _ h
      funext ⟨t,j⟩
      have t0 : t = 0 := Fin.ext (by omega)
      subst t
      exact congrFun h j)
    have inc : select first '' run i o P 0 ⊆ P := image_subset_iff.mpr fun _ h => (h.1 0).1
    rw [Nat.cast_zero,zero_add,one_mul]
    exact e.trans_le (slice_bound i o hd hu keep hp
      (ScalarMatrixRules.map_image f a) (ScalarMatrixRules.map_image (select_has D i) hp)
      inc (image_mono inc) (by rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩; exact (hv.1 0).2))
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact (step i o hd hu keep hp n).trans (add_le_add ih le_rfl)

#print axioms slice_bound
#print axioms tail_bound
#print axioms step
#print axioms total

end Graviterra.ScalarIteration.Signal
end

end ScalarSignalAccounting

section ScalarSignalTrace

/-!
# Graviterra — a finite rank estimate for the output histories

A history invisible to the readout can be charged at the full generic
kernel rate of the unrecorded part. Subtracting that many dimensions
leaves the generic score at each step and just one input charge.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → Space S)} (i o : J → I) (k : K → I)

omit [Fintype J] [Fintype K] in
theorem hidden (hp : D.has P) (keep : Preserves D X)
    {v} (h : v ∈ part (residual i o X) (part (select k) P)) (n : ℕ) :
    column X v n ∈ part (select (read k)) (run i o P n) := by
  refine ⟨lift i o hp keep ⟨h.1.1,h.2⟩ _,?_⟩
  funext p
  exact (congrArg (X^[p.1.val]) (congrFun h.1.2 p.2)).trans (iterate_fixed X.map_zero _)

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (l : WithLinear D ℚ)
  (hu : Admissible D U) (hx : (ambient S).alg.has (ScalarTerms.graph X))
  (keep : Preserves D X) (hp : D.has P)
include hd hp

omit [Module ℚ (Space S)] in
theorem recorded (n : ℕ) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (keep : Preserves D X) :
    score (ranked S) P i o k X ≤ rank (list X (trace i o k P n)) :=
  History.rank_supported hx (image_has (select_has (ambient S).alg k)
    (part_has (graph_residual i o hx) (hd hp))) (hd (observed i o k hp n))
    fun _ h => mark i o k hp keep h n

include cl l hu

theorem missing (n : ℕ) :
    ((n:ℝ)+1)*rank (part (residual i o U) (part (select k) P)) ≤
      rank (part (select (read k)) (run i o P n)) := by
  have p := available i o hp n
  have f := select_has D (read (n := n) k)
  have z : D.has (part (select (read k)) (run i o P n)) :=
    D.cap p (ScalarMatrixRules.map_preimage f (bot_has D))
  have h := History.rank_supported hu.graph
    (part_has (graph_residual i o hu.graph) (part_has (select_has (ambient S).alg k) (hd hp)))
    (hd z) (fun _ a => hidden i o k hp hu.keep a n)
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)+1)).trans
    ((all_iff hd cl l hu.graph hu.keep).mpr hu.avoids n z)

theorem estimate (n : ℕ) :
    rank (trace i o k P n) ≤ rank (select i '' P) + ((n:ℝ)+1)*score (ranked S) P i o k U := by
  have a := total i o hd hu.graph hu.keep hp n
  have b := missing i o k hd cl l hu hp n
  have e : rank (run i o P n) = rank (trace i o k P n) +
      rank (part (select (read k)) (run i o P n)) :=
    nullity (ranks S) (select_has (ambient S).alg (read k)) (hd (available i o hp n))
  rw [projected i o k (hd hp) hu.graph] at a
  linarith only [a,b,e]

theorem baseline (n : ℕ) :
    ((n:ℝ)+1)*score (ranked S) P i o k U ≤ rank (trace i o k P n) :=
  (mul_le_mul_of_nonneg_left (recorded i o k hd hp n hu.graph hu.keep)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans
    ((all_iff hd cl l hu.graph hu.keep).mpr hu.avoids n (observed i o k hp n))

#print axioms hidden
#print axioms recorded
#print axioms missing
#print axioms estimate
#print axioms baseline

end Graviterra.ScalarIteration.Signal
end

end ScalarSignalTrace

section ScalarSignalBound

/-!
# Graviterra — the readout dimension bounds the gain in any projected score

An observation can use many equations and then retain only a short
readout. For the positive deviation the profile term can be charged
to the smaller of these two lengths.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  (i o : J → I) (k : K → I)
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
  {q : ℝ} (hq : 1 ≤ q) {P : Set (I → Space S)} (hp : D.has P)
include hd cl l hu hx keep hq hp

theorem rise :
    q * (score (ranked S) P i o k X - score (ranked S) P i o k U) ≤
      rank (select i '' P) + Fintype.card K * History.curve D X q := by
  obtain ⟨n,t,ht,rfl⟩ := History.split_length hq
  have a := estimate i o k hd cl l hu hp n
  have b := estimate i o k hd cl l hu hp (n+1)
  have e : rank (select prev '' trace i o k P (n+1)) ≤ rank (trace i o k P n) :=
    mono (ranks S) (image_has (select_has (ambient S).alg prev)
      (hd (observed i o k hp (n+1)))) (hd (observed i o k hp n)) (shorter i o k)
  have c := blend_le ht (e.trans a) b
  rw [blend,blend,Nat.cast_succ] at c
  have f := History.per_input hx ht hd cl keep (observed i o k hp (n+1))
  rw [profit,charge,blend] at f
  have g := mul_le_mul_of_nonneg_left (recorded i o k hd hp (n+1) hx keep) (zero_le_one.trans hq)
  linarith only [c,f,g]

theorem smaller :
    q * (score (ranked S) P i o k X - score (ranked S) P i o k U) ≤
      rank (select i '' P) + (min (Fintype.card J) (Fintype.card K) : ℕ) * History.curve D X q := by
  rcases le_total (Fintype.card J) (Fintype.card K) with h|h
  · rw [min_eq_left h]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (zero_le_one.trans hq)).trans
      (History.observation_bound hd cl hx keep l hu hq hp i o k)
  rw [min_eq_right h]
  exact rise i o k hd cl l hu hx keep hq hp

#print axioms rise
#print axioms smaller

end Graviterra.ScalarIteration.Signal
end

end ScalarSignalBound

section ScalarSignalHull

/-!
# Graviterra — the intrinsic histories of a readout

Consider the entire response as a function of the operator. Keep the
histories of its possible outputs under every preserving assignment.
Their least old envelope depends only on this function, irrespective
of how the equations and internal variables were presented.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain Reconstruction

abbrev Readout (S : Hat.System) (K : Type) :=
  (Space S →+ Space S) → Set (K → Space S)

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {K : Type} [Fintype K] {n : ℕ} {F : Readout S K}

def hull (D : Old (Space S)) (F : Readout S K) (n : ℕ) :=
  meetsOf D {w | ∃ (T : Space S →+ Space S), Preserves D T ∧ ∃ v ∈ F T, column T v n = w}

omit [Fintype K] in
theorem realized (keep : Preserves D X) {v} (hv : v ∈ F X) :
    column X v n ∈ hull D F n := fun _ _ h => h ⟨X,keep,v,hv,rfl⟩

omit [Fintype K] in
theorem least_hull {R : Set (Index n K → Space S)} (hr : D.has R)
    (h : ∀ T : Space S →+ Space S, Preserves D T → ∀ v ∈ F T, column T v n ∈ R) : hull D F n ⊆ R := by
  refine fun _ a => a R hr ?_
  rintro _ ⟨T,p,v,e,rfl⟩
  exact h _ p _ e

omit [Fintype K] in
theorem identical {G : Readout S K} (h : ∀ T : Space S →+ Space S, Preserves D T → F T = G T) :
    hull D F n = hull D G n := by
  unfold hull
  congr 1
  ext w
  exact ⟨by rintro ⟨T,p,x,g,rfl⟩; exact ⟨T,p,x,h T p ▸ g,rfl⟩,
         by rintro ⟨T,p,x,g,rfl⟩; exact ⟨T,p,x,(h T p).symm ▸ g,rfl⟩⟩

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
include hd cl

theorem named (F : Readout S K) (n : ℕ) : D.has (hull D F n) := least hd cl _

theorem prefix_eq : select prev '' hull D F (n+1) = hull D F n := by
  apply Subset.antisymm
  · exact image_subset_iff.mpr (least_hull (D.pull prev (named hd cl F n))
      fun _ p _ h => realized p h)
  refine least_hull (ScalarMatrixRules.map_image (select_has D prev) (named hd cl F _)) ?_
  exact fun _ p _ h => ⟨_,realized p h,rfl⟩

theorem suffix_le : select next '' hull D F (n+1) ⊆ hull D F n := by
  refine image_subset_iff.mpr (least_hull (D.pull next (named hd cl F n)) ?_)
  intro T p x h
  have e : select next (column T x (n+1)) = T ∘ column T x n :=
    funext fun j => iterate_succ_apply' T j.1.val _
  rw [mem_preimage,e]
  exact p (named hd cl F n) _ (realized p h)

def width (D : Old (Space S)) (F : Readout S K) (n : ℕ) := rank (hull D F n)
def increment (D : Old (Space S)) (F : Readout S K) (n : ℕ) := rank (fibre (hull D F n))

theorem add_one (n : ℕ) : width D F (n+1) = width D F n + increment D F (n+1) := by
  have e : rank (hull D F (n+1)) = rank (select prev '' hull D F (n+1)) +
      rank (fibre (hull D F (n+1))) :=
    nullity (ranks S) (select_has (ambient S).alg prev) (hd (named hd cl F _))
  rwa [prefix_eq hd cl] at e

theorem declining : Antitone (increment D F) := by
  apply antitone_nat_of_succ_le
  intro m
  have a := named hd cl F
  refine le_trans ?_ (smaller_fibre (hd (a m)))
  apply mono (ranks S) (fibre_has (hd (a _))) (fibre_has (hd (old_window (a m))))
  intro v hv
  refine ⟨⟨?_,suffix_le hd cl ⟨v,hv.1,rfl⟩⟩,hv.2⟩
  change select prev v ∈ hull D F m
  rw [← prefix_eq hd cl]
  exact ⟨_,hv.1,rfl⟩

theorem supporting (n j : ℕ) :
    width D F j ≤ width D F n + ((j:ℝ)-n)*increment D F (n+1) :=
  History.tangent (add_one hd cl) (declining hd cl) n j

#print axioms identical
#print axioms prefix_eq
#print axioms suffix_le
#print axioms add_one
#print axioms declining
#print axioms supporting

end Graviterra.ScalarIteration.Signal
end

end ScalarSignalHull

section ScalarSignalCost

/-!
# Graviterra — the excess cost of the recorded histories

The old hull has rank between m times the reference score and that
quantity plus the original input rank. The optimal additive constant
depends only on the responses under preserving assignments.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain

variable {S : Hat.System} {D : Old (Space S)} {U X : Space S →+ Space S}
  {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {F G : Readout S K} {P : Set (I → Space S)}

def overhead (D : Old (Space S)) (U : Space S →+ Space S) (F : Readout S K) : ℝ :=
  ⨆ n : ℕ, width D F n - ((n:ℝ)+1) * rank (F U)

def Presents (D : Old (Space S)) (F : Readout S K) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (P : Set (I → Space S))
    (i o : J → I) (k : K → I), D.has P ∧ F = response P i o k

omit [Fintype K] in
theorem overhead_eq (h : ∀ T : Space S →+ Space S, Preserves D T → F T = G T)
    (keep : Preserves D U) : overhead D U F = overhead D U G := by
  simp only [overhead,width,identical h,h U keep]

omit [Fintype K] in
theorem overhead_le {a : ℝ} (h : ∀ n : ℕ, width D F n ≤ a + ((n:ℝ)+1) * rank (F U)) :
    overhead D U F ≤ a := ciSup_le fun n => sub_le_iff_le_add.mpr (h n)

variable (i o : J → I) (k : K → I) (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (hp : D.has P)
include hd cl

include hp in
theorem hull_trace (n : ℕ) :
    width D (response P i o k) n ≤ rank (trace i o k P n) :=
  mono (ranks S) (hd (named hd cl _ _)) (hd (observed i o k hp n))
    (least_hull (observed i o k hp n) fun _ p _ h => mark i o k hp p h n)

theorem recorded_hull (hf : Presents D F)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X) (n : ℕ) :
    rank (F X) ≤ rank (list X (hull D F n)) := by
  obtain ⟨I,J,_,_,P,i,o,k,p,rfl⟩ := hf
  exact History.rank_supported hx (image_has (select_has (ambient S).alg k)
    (part_has (graph_residual i o hx) (hd p))) (hd (named hd cl _ _))
    fun _ h => realized keep h

variable [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
include l hu

include hp in
theorem original_charge :
    overhead D U (response P i o k) ≤ rank (select i '' P) :=
  overhead_le fun n => (hull_trace i o k hd cl hp n).trans (estimate i o k hd cl l hu hp n)

variable (hf : Presents D F)
include hf

theorem spending (n : ℕ) :
    width D F n ≤ overhead D U F + ((n:ℝ)+1)*rank (F U) := by
  apply sub_le_iff_le_add.mp
  refine le_ciSup (f := fun m : ℕ => width D F m - ((m:ℝ)+1)*rank (F U)) ?_ n
  obtain ⟨I,J,_,_,P,i,o,k,p,rfl⟩ := hf
  refine ⟨rank (select i '' P),?_⟩
  rintro _ ⟨m,rfl⟩
  exact sub_le_iff_le_add.mpr
    ((hull_trace i o k hd cl p m).trans (estimate i o k hd cl l hu p m))

theorem unavoidable (n : ℕ) :
    ((n:ℝ)+1)*rank (F U) ≤ width D F n :=
  (mul_le_mul_of_nonneg_left (recorded_hull hd cl hf hu.graph hu.keep n)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans
    ((all_iff hd cl l hu.graph hu.keep).mpr hu.avoids n (named hd cl F n))

theorem nonnegative : 0 ≤ overhead D U F :=
  le_of_add_le_add_right (by rw [zero_add]; exact
    (unavoidable hd cl l hu hf 0).trans (spending hd cl l hu hf 0))

#print axioms overhead_eq
#print axioms original_charge
#print axioms spending
#print axioms unavoidable
#print axioms nonnegative

end Graviterra.ScalarIteration.Signal
end

end ScalarSignalCost

section ScalarSignalLimit

/-!
# Graviterra — asymptotic rank of the output histories

Concavity forces the overhead estimates to increase to their least
upper bound. The reference score is the asymptotic marginal rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Filter Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X U : Space S →+ Space S}
  {K : Type} [Fintype K] {F : Readout S K}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
  (hf : Presents D F)
include hd cl l hu hf

theorem marginal_lower (n : ℕ) : rank (F U) ≤ increment D F (n+1) := by
  by_contra! a
  obtain ⟨m,h⟩ := exists_nat_gt
    ((width D F n - (n:ℝ)*increment D F (n+1) - rank (F U)) /
      (rank (F U) - increment D F (n+1)))
  have b := (div_lt_iff₀ (sub_pos.mpr a)).mp h
  linarith only [unavoidable hd cl l hu hf m,supporting (F := F) hd cl n m,b]

theorem increasing :
    Monotone (fun n : ℕ => width D F n - ((n:ℝ)+1)*rank (F U)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [add_one hd cl,Nat.cast_succ]
  linarith only [marginal_lower hd cl l hu hf n]

theorem asymptotic : Tendsto
    (fun n : ℕ => width D F n - ((n:ℝ)+1)*rank (F U)) atTop (nhds (overhead D U F)) := by
  apply tendsto_atTop_ciSup (increasing hd cl l hu hf)
  refine ⟨overhead D U F,?_⟩
  rintro _ ⟨n,rfl⟩
  exact sub_le_iff_le_add.mpr (spending hd cl l hu hf n)

theorem marginal_limit :
    Tendsto (fun n : ℕ => increment D F (n+1)) atTop (nhds (rank (F U))) := by
  let a := fun n : ℕ => width D F n - ((n:ℝ)+1)*rank (F U)
  have b : Tendsto a atTop (nhds (overhead D U F)) := asymptotic hd cl l hu hf
  have c := ((b.comp (tendsto_add_atTop_nat 1)).sub b).add
    (tendsto_const_nhds (x := rank (F U)))
  rw [sub_self,zero_add] at c
  refine c.congr' (Eventually.of_forall fun n => ?_)
  change a (n+1) - a n + rank (F U) = increment D F (n+1)
  simp only [a,add_one hd cl,Nat.cast_succ]
  ring

theorem intrinsic_bound (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
    {q : ℝ} (hq : 1 ≤ q) :
    q * (rank (F X) - rank (F U)) ≤ overhead D U F + Fintype.card K * History.curve D X q := by
  obtain ⟨n,t,ht,rfl⟩ := History.split_length hq
  have c := blend_le ht (spending hd cl l hu hf n) (spending hd cl l hu hf (n+1))
  rw [blend,blend,Nat.cast_succ] at c
  have f := History.per_input hx ht hd cl keep (named hd cl F (n+1))
  rw [profit,charge,prefix_eq hd cl,blend] at f
  have g := mul_le_mul_of_nonneg_left (recorded_hull hd cl hf hx keep (n+1)) (zero_le_one.trans hq)
  unfold width at c
  linarith only [c,f,g]

#print axioms marginal_lower
#print axioms increasing
#print axioms asymptotic
#print axioms marginal_limit
#print axioms intrinsic_bound

end Graviterra.ScalarIteration.Signal
end

end ScalarSignalLimit

section ScalarSignalExact

/-!
# Graviterra — the cost of a consecutive test is read off at its own length

For an old constraint on consecutive entries record only the first
entry. The final increment of its history hull equals the reference
score. All longer histories therefore add exactly that same rank.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {U X : Space S →+ Space S}
  {K : Type} [Fintype K] {n : ℕ} {P : Set (Index (n+1) K → Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (hp : D.has P)

def initial (P : Set (Index (n+1) K → Space S)) : Readout S K := response P prev next first

include hp

theorem presented : Presents D (initial P) :=
  ⟨_,_,inferInstance,inferInstance,_,prev,next,first,hp,rfl⟩

omit [Fintype K] in
theorem inside : hull D (initial P) (n+1) ⊆ P := by
  apply least_hull hp
  rintro T _ _ ⟨v,hv,rfl⟩
  rw [as_column (show v ∈ list T P from hv)]
  exact hv.1

include hd

theorem initial_rank (hx : (ambient S).alg.has (ScalarTerms.graph X)) :
    rank (initial P X) = rank (list X P) := (rank_first hx (hd hp)).symm

include cl
theorem cost_bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    width D (initial P) n + t*increment D (initial P) (n+1) ≤ charge t P := by
  have a := named hd cl (initial P) (n+1)
  have f := select_has (ambient S).alg (prev (J := K) (n := n+1))
  have b := blend_le ht
    (mono (ranks S) (image_has f (hd a)) (image_has f (hd hp)) (image_mono (inside hp)))
    (mono (ranks S) (hd a) (hd hp) (inside hp))
  change charge t (hull D (initial P) (n+1)) ≤ charge t P at b
  rw [charge_eq t (hd a),prefix_eq hd cl] at b
  exact b

variable [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
include l hu

theorem terminal : increment D (initial P) (n+1) = rank (initial P U) := by
  apply le_antisymm _ (marginal_lower hd cl l hu (presented hp) n)
  have a := slice_bound prev next hd hu.graph hu.keep hp
    (named hd cl (initial P) (n+1)) (named hd cl (initial P) n)
    (inside hp) (prefix_eq hd cl).subset (suffix_le hd cl)
  change width D (initial P) (n+1) ≤ width D (initial P) n + rank (list U P) at a
  rw [add_one hd cl,← initial_rank hd hp hu.graph] at a
  exact le_of_add_le_add_left a

theorem exact_cost :
    overhead D U (initial P) = width D (initial P) n - ((n:ℝ)+1)*rank (initial P U) := by
  refine le_antisymm (overhead_le ?_)
    (sub_le_iff_le_add.mpr (spending hd cl l hu (presented hp) n))
  intro j
  have s := supporting (F := initial P) hd cl n j
  rw [terminal hd cl hp l hu] at s
  linarith only [s]

theorem linear_after (j : ℕ) (h : n ≤ j) :
    width D (initial P) j = overhead D U (initial P) + ((j:ℝ)+1)*rank (initial P U) := by
  apply le_antisymm (spending hd cl l hu (presented hp) j)
  rw [exact_cost hd cl hp l hu]
  exact le_sub_iff_add_le.mp (increasing hd cl l hu (presented hp) h)

#print axioms inside
#print axioms cost_bound
#print axioms terminal
#print axioms exact_cost
#print axioms linear_after

end Graviterra.ScalarIteration.Signal
end

end ScalarSignalExact

section ScalarSignalRecovery

/-!
# Graviterra — the full real profile is the optimal intrinsic readout gain

The set of admissible experiments and their costs do not depend on q.
At every real q ≥ 1 the best net gain is attained by reading the first
entry of an old constraint on consecutive entries.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {U X : Space S →+ Space S}
  {K : Type} [Fintype K] {n : ℕ} {t q : ℝ} {P : Set (Index (n+1) K → Space S)}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  [Module ℚ (Space S)] (l : WithLinear D ℚ) (hu : Admissible D U)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

def net (D : Old (Space S)) (U X : Space S →+ Space S) (F : Readout S K) (q : ℝ) :=
  q * (rank (F X) - rank (F U)) - overhead D U F

include hd cl l hu hx

theorem dominates (hp : D.has P) (ht : t ∈ Icc (0:ℝ) 1) :
    profit X t P ≤ net D U X (initial P) ((n:ℝ)+1+t) := by
  have a := cost_bound hd cl hp t ht
  rw [terminal hd cl hp l hu] at a
  rw [profit,net,initial_rank hd hp hx,exact_cost hd cl hp l hu]
  linarith only [a]

include keep

theorem tight (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) (K : Type) [Fintype K] :
    ∃ P : Set (Index (n+1) K → Space S), D.has P ∧
      net D U X (initial P) ((n:ℝ)+1+t) = Fintype.card K * History.curve D X ((n:ℝ)+1+t) := by
  obtain ⟨P,hp,e⟩ := (History.optimal_width hd cl l hx keep ht n K).1
  have hq : 1 ≤ (n:ℝ)+1+t := by linarith only [ht.1,Nat.cast_nonneg (α := ℝ) n]
  refine ⟨P,hp,le_antisymm ?_ (e.symm.trans_le (dominates hd cl l hu hx hp ht))⟩
  unfold net
  rw [sub_le_iff_le_add,add_comm (_ * _)]
  exact intrinsic_bound hd cl l hu (presented hp) hx keep hq

theorem recovery (hq : 1 ≤ q) (K : Type) [Fintype K] :
    IsGreatest {z : ℝ | ∃ F : Readout S K, Presents D F ∧ net D U X F q = z}
      (Fintype.card K * History.curve D X q) := by
  constructor
  · obtain ⟨n,t,ht,rfl⟩ := History.split_length hq
    obtain ⟨P,hp,e⟩ := tight hd cl l hu hx keep n ht K
    exact ⟨initial P,presented hp,e⟩
  rintro _ ⟨F,hF,rfl⟩
  rw [net,sub_le_iff_le_add,add_comm (_ * _)]
  exact intrinsic_bound hd cl l hu hF hx keep hq

theorem unary (hq : 1 ≤ q) :
    IsGreatest {z : ℝ | ∃ F : Readout S Unit, Presents D F ∧ net D U X F q = z}
      (History.curve D X q) := by
  simpa using recovery hd cl l hu hx keep hq Unit

theorem exact_cutoff (hq : 1 ≤ q) :
    (∀ F : Readout S Unit, Presents D F → q * (rank (F X) - rank (F U)) ≤ overhead D U F)
      ↔ q * rate D X ≤ 1 := by
  rw [← History.cutoff hd cl hx keep l hu]
  obtain ⟨⟨F,hF,e⟩,b⟩ := unary hd cl l hu hx keep hq
  refine ⟨fun h => le_antisymm (e ▸ sub_nonpos.mpr (h F hF))
    (History.curve_nonneg hd cl keep _),?_⟩
  intro h G hG
  exact sub_nonpos.mp ((b ⟨G,hG,rfl⟩).trans_eq h)

#print axioms dominates
#print axioms tight
#print axioms recovery
#print axioms unary
#print axioms exact_cutoff

end Graviterra.ScalarIteration.Signal
end

end ScalarSignalRecovery

section RealDegreeBounds

/-!
# Graviterra — sharp envelopes from the integer degree law

In the cell [k+1,k+2], convexity gives the chord as an upper bound.
Extending the preceding and following unit secants gives two lower
bounds. The difference is controlled by precisely two adjacent atoms.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration

def knot (k : ℕ) : ℝ := (k:ℝ)+1

theorem knot_succ (k : ℕ) : knot (k+1) = knot k + 1 := by
  rw [knot,knot,Nat.cast_succ]

theorem knot_mono : Monotone knot := fun _ _ h => add_le_add (Nat.cast_le.mpr h) le_rfl

theorem knot_one (k : ℕ) : 1 ≤ knot k := le_add_of_nonneg_left (Nat.cast_nonneg _)

structure Fits (p : DegreeLaw) (f : ℝ → ℝ) : Prop where
  profile : Profile f
  sample : ∀ k, f (knot k) = p.transform k

def chord (p : DegreeLaw) (k : ℕ) (t : ℝ) := p.transform k + t * p.cdf k

def width (p : DegreeLaw) (k : ℕ) (t : ℝ) :=
  min (t * p.mass k) ((1-t) * p.mass (k+1))

theorem chord_eq (p : DegreeLaw) (k : ℕ) (t : ℝ) :
    chord p k t = (1-t)*p.transform k + t*p.transform (k+1) := by
  rw [chord,← DegreeLaw.step]
  ring

variable {p : DegreeLaw} {f : ℝ → ℝ} {k : ℕ} {t : ℝ}

theorem width_nonneg (p : DegreeLaw) (k : ℕ) (h : t ∈ Icc (0:ℝ) 1) :
    0 ≤ width p k t :=
  le_min (mul_nonneg h.1 (p.finite_nonneg k))
    (mul_nonneg (sub_nonneg.mpr h.2) (p.finite_nonneg _))

theorem Profile.before (h : Profile f) (m x : ℝ) (le : m ≤ x) :
    (f m - f (m-1)) * (x-m) ≤ f x - f m := by
  rcases le.eq_or_lt with rfl|lt
  · rw [sub_self,mul_zero,sub_self]
  have e := h.convex.slope_mono_adjacent (mem_univ (m-1)) (mem_univ x)
    (sub_lt_self m zero_lt_one) lt
  rw [show m-(m-1) = 1 by ring,div_one] at e
  exact (le_div_iff₀ (sub_pos.mpr lt)).mp e

theorem Profile.after (h : Profile f) (m x : ℝ) (le : x ≤ m) :
    f m - f x ≤ (f (m+1)-f m) * (m-x) := by
  rcases le.eq_or_lt with rfl|lt
  · rw [sub_self,sub_self,mul_zero]
  have e := h.convex.slope_mono_adjacent (mem_univ x) (mem_univ (m+1)) lt (lt_add_one m)
  rw [add_sub_cancel_left,div_one] at e
  exact (div_le_iff₀ (sub_pos.mpr lt)).mp e

namespace Fits
variable (h : Fits p f)
include h

theorem prior (k : ℕ) :
    f (knot k) - f (knot k - 1) = p.cdf k - p.mass k := by
  rw [DegreeLaw.cdf,Finset.sum_range_succ,add_sub_cancel_right]
  cases k with
  | zero =>
    have e : knot 0 = 1 := by simp [knot]
    rw [e,h.profile.vanish _ le_rfl,sub_self,h.profile.vanish _ zero_le_one,sub_self,
      Finset.range_zero,Finset.sum_empty]
  | succ k =>
    have e : knot (k+1)-1 = knot k := by rw [knot_succ,add_sub_cancel_right]
    rw [e,h.sample,h.sample,DegreeLaw.step]
    rfl

theorem following (k : ℕ) :
    f (knot (k+1)+1) - f (knot (k+1)) = p.cdf k + p.mass (k+1) := by
  rw [← knot_succ,h.sample,h.sample,DegreeLaw.step,DegreeLaw.cdf,Finset.sum_range_succ]
  rfl

theorem upper (ht : t ∈ Icc (0:ℝ) 1) : f (knot k + t) ≤ chord p k t := by
  have e := h.profile.convex.2 (mem_univ (knot k)) (mem_univ (knot (k+1)))
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,h.sample,h.sample,knot_succ] at e
  rw [chord_eq,show knot k + t = (1-t)*knot k + t*(knot k+1) by ring]
  exact e

theorem lower (ht : t ∈ Icc (0:ℝ) 1) :
    chord p k t - f (knot k + t) ≤ width p k t := by
  apply le_min
  · have a := h.profile.before (knot k) (knot k+t) (le_add_of_nonneg_right ht.1)
    rw [h.prior,h.sample,add_sub_cancel_left] at a
    unfold chord
    linarith only [a]
  have a := h.profile.after (knot (k+1)) (knot k+t) (by rw [knot_succ]; exact add_le_add le_rfl ht.2)
  rw [h.following,h.sample,knot_succ,add_sub_add_left_eq_sub] at a
  have b := DegreeLaw.step p k
  unfold chord
  linarith only [a,b]

theorem band (k : ℕ) (ht : t ∈ Icc (0:ℝ) 1) :
    chord p k t - f (knot k + t) ∈ Icc 0 (min (t*p.mass k) ((1-t)*p.mass (k+1))) :=
  ⟨sub_nonneg.mpr (h.upper ht),h.lower ht⟩

#print axioms prior
#print axioms following
#print axioms upper
#print axioms lower
#print axioms band

end Fits
end Graviterra.RealDegree
end

end RealDegreeBounds

section RealDegreeModels

/-!
# Graviterra — admissible profiles with prescribed locations of the atoms

A location for atom i may be any real number at least one and at least i.
The second condition permits moving two consecutive atoms together,
while ensuring every evaluation is given by a finite sum.
-/

noncomputable section
namespace Graviterra.RealDegree
open Set ScalarIteration Finset

def Located (r : ℕ → ℝ) : Prop := ∀ i, 1 ≤ r i ∧ (i:ℝ) ≤ r i

def model (p : DegreeLaw) (r : ℕ → ℝ) (x : ℝ) := ∑' i, p.mass i * hinge x (r i)

variable {r : ℕ → ℝ} (hr : Located r) (p : DegreeLaw)
include hr

theorem Located.cutoff {x : ℝ} {n : ℕ} (le : x ≤ (n:ℝ)) :
    model p r x = ∑ i ∈ range n, p.mass i * hinge x (r i) := by
  apply tsum_eq_sum
  intro i hi
  have h : (n:ℝ) ≤ (i:ℝ) := Nat.cast_le.mpr (le_of_not_gt (mt mem_range.mpr hi))
  rw [hinge,max_eq_right (sub_nonpos.mpr (le.trans (h.trans (hr i).2))),mul_zero]

theorem Located.profile : Profile (model p r) := by
  constructor
  · refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    obtain ⟨n,hn⟩ := exists_nat_ge (max (a*x+b*y) (max x y))
    obtain ⟨z,u⟩ := max_le_iff.mp hn
    obtain ⟨ux,uy⟩ := max_le_iff.mp u
    rw [hr.cutoff p z,hr.cutoff p ux,hr.cutoff p uy,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_left (hinge_convex x y a b (r i) ha hb hab)
      (p.finite_nonneg i)).trans_eq (by ring)
  · intro x y h
    obtain ⟨n,hn⟩ := exists_nat_ge y
    rw [hr.cutoff p (h.trans hn),hr.cutoff p hn]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sub_nonneg.mp (difference h (r i)).1) (p.finite_nonneg i)
  · intro x y h
    obtain ⟨n,hn⟩ := exists_nat_ge y
    have m : ∑ i ∈ range n, p.mass i ≤ 1 :=
      (p.total.summable.sum_le_tsum (range n) (fun i _ => p.finite_nonneg i)).trans
        (p.total.tsum_eq.trans_le (sub_le_self _ p.infinity_nonneg))
    rw [hr.cutoff p hn,hr.cutoff p (h.trans hn),← sum_sub_distrib]
    refine le_trans ?_ (mul_le_of_le_one_left (sub_nonneg.mpr h) m)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (difference h (r i)).2 (p.finite_nonneg i)
  intro x h
  have e (i : ℕ) : hinge x (r i) = 0 := max_eq_right (sub_nonpos.mpr (h.trans (hr i).1))
  simp [model,e]

omit hr

theorem standard : Located knot :=
  fun i => ⟨knot_one i,(lt_add_one (i:ℝ)).le⟩

def polygon (p : DegreeLaw) := model p knot

theorem polygon_chord (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    polygon p (knot k + t) = chord p k t := by
  have x : knot k + t ≤ knot (k+1) := by rw [knot_succ]; exact add_le_add le_rfl ht.2
  have z : knot k + t ≤ ((k+1+1:ℕ):ℝ) := by
    rw [Nat.cast_succ]
    exact x
  have a : ∑ i ∈ range (k+1), ((k:ℝ)-(i:ℝ))*p.mass i = p.transform k := by
    rw [sum_range_succ,sub_self,zero_mul,add_zero]
    rfl
  have zero : hinge (knot k+t) (knot (k+1)) = 0 := max_eq_right (sub_nonpos.mpr x)
  rw [polygon,standard.cutoff p z,sum_range_succ,zero,mul_zero,add_zero,chord,← a,DegreeLaw.cdf,mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have e : knot i ≤ knot k+t :=
    (knot_mono (Nat.le_of_lt_succ (mem_range.mp hi))).trans (le_add_of_nonneg_right ht.1)
  rw [hinge,max_eq_left (sub_nonneg.mpr e)]
  unfold knot
  ring

theorem polygon_fits : Fits p (polygon p) := by
  refine ⟨standard.profile p,?_⟩
  intro k
  simpa only [chord,add_zero,zero_mul] using
    polygon_chord p k (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)

#print axioms Located.cutoff
#print axioms Located.profile
#print axioms polygon_chord
#print axioms polygon_fits

end Graviterra.RealDegree
end

end RealDegreeModels

section RealDegreeMerge

/-!
# Graviterra — merging a pair of adjacent masses

Place both masses a and b at their common barycentre m + b/(a+b).
All integer values survive this move. The cost is calculated before any
division by a positive mass, so the formula includes the empty pair.
-/

noncomputable section
namespace Graviterra.RealDegree
open ScalarIteration Finset

variable (p : DegreeLaw) (k : ℕ)

def share (p : DegreeLaw) (k : ℕ) := p.mass (k+1) / (p.mass k + p.mass (k+1))

theorem share_unit : share p k ∈ Set.Icc (0:ℝ) 1 := by
  have a := p.finite_nonneg k
  have b := p.finite_nonneg (k+1)
  refine ⟨div_nonneg b (add_nonneg a b),?_⟩
  rcases (add_nonneg a b).eq_or_lt with e|e
  · rw [share,← e,div_zero]
    exact zero_le_one
  exact (div_le_one e).mpr (le_add_of_nonneg_left a)

theorem share_mass :
    (p.mass k + p.mass (k+1)) * share p k = p.mass (k+1) := by
  by_cases e : p.mass k + p.mass (k+1) = 0
  · rw [e,zero_mul]
    linarith only [e,p.finite_nonneg k,p.finite_nonneg (k+1)]
  exact mul_div_cancel₀ _ e

def move (p : DegreeLaw) (k i : ℕ) :=
  if i = k ∨ i = k+1 then knot k + share p k else knot i

theorem located_move : Located (move p k) := by
  intro i
  unfold move
  split
  · next e =>
    have g := le_add_of_nonneg_right (a := knot k) (share_unit p k).1
    refine ⟨(knot_one k).trans g,le_trans ?_ g⟩
    rcases e with rfl|rfl
    · exact (lt_add_one _).le
    rw [Nat.cast_succ]
    exact le_rfl
  exact standard i

def merged (p : DegreeLaw) (k : ℕ) := model p (move p k)

theorem merge_difference (x : ℝ) :
    merged p k x = polygon p x +
      p.mass k * (hinge x (knot k + share p k) - hinge x (knot k)) +
      p.mass (k+1) * (hinge x (knot k + share p k) - hinge x (knot (k+1))) := by
  let a := p.mass k * (hinge x (knot k + share p k) - hinge x (knot k))
  let b := p.mass (k+1) * (hinge x (knot k + share p k) - hinge x (knot (k+1)))
  have point (i : ℕ) :
      p.mass i * hinge x (move p k i) = p.mass i * hinge x (knot i) +
        (if i = k then a else 0) + (if i = k+1 then b else 0) := by
    by_cases u : i = k
    · subst i
      simp [move,a]
      ring
    by_cases v : i = k+1
    · subst i
      simp [move,b]
      ring
    simp [move,u,v]
  obtain ⟨m,hm⟩ := exists_nat_ge x
  let n := m+(k+1)+1
  have le : x ≤ (n:ℝ) := hm.trans (Nat.cast_le.mpr (by unfold n; omega))
  have u : k ∈ range n := mem_range.mpr (by unfold n; omega)
  have v : k+1 ∈ range n := mem_range.mpr (by unfold n; omega)
  rw [merged,polygon,(located_move p k).cutoff p le,standard.cutoff p le]
  simp only [point,sum_add_distrib,sum_ite_eq',ite_eq_left u,ite_eq_left v]
  rfl

theorem merge_formula (x : ℝ) :
    merged p k x = polygon p x +
      max ((p.mass k + p.mass (k+1)) * (x-knot k) - p.mass (k+1)) 0 -
      p.mass k * hinge x (knot k) - p.mass (k+1) * hinge x (knot k+1) := by
  have e : (p.mass k + p.mass (k+1)) * hinge x (knot k + share p k) =
      max ((p.mass k + p.mass (k+1)) * (x-knot k) - p.mass (k+1)) 0 := by
    rw [hinge,mul_max_of_nonneg _ _ (add_nonneg (p.finite_nonneg k) (p.finite_nonneg (k+1))),
      mul_zero,← sub_sub,mul_sub,share_mass]
  rw [merge_difference,knot_succ,← e]
  ring

theorem same_integer (i : ℕ) : merged p k (knot i) = p.transform i := by
  rw [merge_formula,(polygon_fits p).sample]
  have w := add_nonneg (p.finite_nonneg k) (p.finite_nonneg (k+1))
  rcases le_or_gt i k with ik|ik
  · have h := knot_mono ik
    have e : (p.mass k + p.mass (k+1)) * (knot i - knot k) - p.mass (k+1) ≤ 0 :=
      sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos w (sub_nonpos.mpr h)).trans
        (p.finite_nonneg _))
    simp only [max_eq_right e,hinge,max_eq_right (sub_nonpos.mpr h),
      max_eq_right (sub_nonpos.mpr (h.trans (lt_add_one _).le)),mul_zero,sub_zero,add_zero]
  have h : knot k + 1 ≤ knot i := (knot_succ k).symm.trans_le (knot_mono ik)
  have e : 0 ≤ (p.mass k + p.mass (k+1)) * (knot i - knot k) - p.mass (k+1) := by
    have a : 1 ≤ knot i - knot k := by linarith only [h]
    linarith only [p.finite_nonneg k,mul_le_mul_of_nonneg_left a w]
  rw [max_eq_left e,hinge,hinge,max_eq_left (sub_nonneg.mpr h),
    max_eq_left (sub_nonneg.mpr ((lt_add_one _).le.trans h))]
  ring

theorem merged_fits : Fits p (merged p k) :=
  ⟨(located_move p k).profile p,same_integer p k⟩

#print axioms share_unit
#print axioms share_mass
#print axioms merge_formula
#print axioms same_integer
#print axioms merged_fits

end Graviterra.RealDegree
end

end RealDegreeMerge
