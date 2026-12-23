module

public import TetraStereo.TreeBound
public import TetraStereo.Cuts

/-!
# The two-forest cut test for arbitrary cross weights

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The input is the combinatorial prefix law. Restricting to a block
after a fixed predecessor set preserves that law. Consequently two
induced forests can be sampled independently and concatenated.
-/

noncomputable section
open Finset
namespace Graviterra.Delay

private theorem block_forest {I V : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq V]
    (q : V → V → ℕ) (F : V → Finset V → ℕ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (mono : ∀ i, Monotone (F i))
    (floors : ∀ i j, i ≠ j → ∀ S T : Finset V, j ∉ S → i ∉ T →
        q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (f : I → V) (inj : Function.Injective f) (P T : Finset V)
    (sub : P ⊆ T) (out : ∀ i, f i ∉ P) (inn : ∀ i, f i ∈ T)
    (forest : ∀ k i, 0 < q (f k) (f i) → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a d, 0 < q (f a) (f d) → c a = true → c d = false → a = k ∧ d = i)
    (B : I → ℕ) (bp : ∀ i, 0 < B i) (room : ∀ i, B i ≤ F (f i) P) :
    ∃ n : ℕ, ∃ p : (I → Fin n) → ℝ, ∃ r x : (I → Fin n) → I → ℕ,
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧ (∀ a, Function.Injective (r a)) ∧
      (∀ a i, x a i = B i + ∑ k, if r a k < r a i then q (f i) (f k) * x a k else 0) ∧
      ∀ i, (∑ a, p a * x a i) ≤ F (f i) T := by
  let G := fun i (U : Finset I) => F (f i) (P ∪ U.image f)
  let Q := fun i j => q (f i) (f j)
  have mg (i) : Monotone (G i) := fun _ _ h => mono _ (union_subset_union (Subset.refl _) (image_mono f h))
  have ex (i : I) (U : Finset I) (ne : i ∉ U) : f i ∉ P ∪ U.image f := by
    intro h
    obtain ⟨u,hu,e⟩ := mem_image.mp ((mem_union.mp h).resolve_left (out i))
    exact ne (inj e ▸ hu)
  have fg (i j : I) (ne : i ≠ j) (U D : Finset I) (hu : j ∉ U) (hd : i ∉ D) :
      Q i j ≤ (G i (insert j U) - G i U) / G j D + (G j (insert i D) - G j D) / G i U := by
    simpa only [G,Q,image_insert,union_insert] using
      floors _ _ (inj.ne ne) _ _ (ex j U hu) (ex i D hd)
  obtain ⟨n,p,r,x,np,mass,inr,law,cost⟩ :=
    forest_budget Q B G bp (by simpa [G] using room) (fun _ _ => symm _ _) (fun _ => diag _)
      forest mg fg
  obtain ⟨z,nz⟩ : ∃ a, p a ≠ 0 := by
    by_contra! h
    simp [h] at mass
  let good := fun a => if p a = 0 then z else a
  have valid (a) : p (good a) ≠ 0 := by
    unfold good
    split
    · exact nz
    · assumption
  refine ⟨n,p,fun a => r (good a),fun a => x (good a),np,mass,fun a => inr _,?_,?_⟩
  · intro a i
    dsimp only
    rw [law _ (valid a) i]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [show Q k i = q (f i) (f k) from symm _ _]
  intro i
  have subset : P ∪ univ.image f ⊆ T := by
    apply union_subset sub
    intro k hk
    obtain ⟨u,_,rfl⟩ := mem_image.mp hk
    exact inn _
  refine le_trans (le_of_eq ?_) ((cost i).trans (Nat.cast_le.mpr (mono _ subset)))
  apply sum_congr rfl
  intro a _
  by_cases h : p a = 0 <;> simp [good,h]

private theorem integral_load {J : Type*} [Fintype J]
    (f : J → ℕ) (q : J → J → ℕ) (D : J → ℕ) (Z : J → ℝ)
    (law : ∀ j, Z j = D j + ∑ k, if f k < f j then (q j k:ℝ) * Z k else 0) :
    ∃ Y : J → ℕ, (∀ j, (Y j:ℝ) = Z j) ∧
     ∀ j, Y j = D j + ∑ k, if f k < f j then q j k * Y k else 0 := by
  have ex : ∀ n j, f j < n → ∃ x : ℕ, (x:ℝ) = Z j := by
    intro n
    induction n with
    | zero => exact fun j h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro j hj
      have terms (k : J) : ∃ x : ℕ, (x:ℝ) =
          if f k < f j then (q j k:ℝ) * Z k else 0 := by
        split
        next h =>
          obtain ⟨y,hy⟩ := ih k (by omega)
          exact ⟨q j k * y,by rw [Nat.cast_mul,hy]⟩
        next => exact ⟨0,Nat.cast_zero⟩
      choose Y hY using terms
      exact ⟨D j + ∑ k, Y k,by rw [law,Nat.cast_add,Nat.cast_sum]; simp only [hY]⟩
  choose Y hY using (fun j => ex (f j + 1) j (Nat.lt_succ_self _))
  refine ⟨Y,hY,fun j => Nat.cast_injective (R := ℝ) ?_⟩
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,hY]
  exact law _

/-- The two-forest cut conclusion, including the overshoot factor l.
Orders on the left and right parts are sampled independently and
concatenated with all vertices in the left block first. -/
public theorem forest_cut {I J V : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq V] [Fintype V]
    (q : V → V → ℕ) (b : V → ℕ) (F : V → Finset V → ℕ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (pos : ∀ i, 0 < b i) (base : ∀ i, b i ≤ F i ∅)
    (mono : ∀ i, Monotone (F i))
    (floors : ∀ i j, i ≠ j → ∀ S T : Finset V, j ∉ S → i ∉ T →
        q i j ≤ (F i (insert j S) - F i S) / F j T + (F j (insert i T) - F j T) / F i S)
    (left : I → V) (right : J → V)
    (linj : Function.Injective left) (rinj : Function.Injective right)
    (S : Finset V) (inside : ∀ i, left i ∈ S) (outside : ∀ j, right j ∉ S)
    (first : ∀ k i, 0 < q (left k) (left i) → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a d, 0 < q (left a) (left d) → c a = true → c d = false → a = k ∧ d = i)
    (last : ∀ k i, 0 < q (right k) (right i) → ∃ c : J → Bool, c k = true ∧ c i = false ∧
      ∀ a d, 0 < q (right a) (right d) → c a = true → c d = false → a = k ∧ d = i)
    (l : ℝ) (nl : 0 ≤ l)
    (test : ∀ j, (b (right j) : ℝ) + (∑ i, (q (right j) (left i) : ℝ) * F (left i) S)
      ≤ l * F (right j) S) :
    ∃ n m : ℕ, ∃ (p : (I → Fin n) → ℝ) (s : (J → Fin m) → ℝ),
    ∃ (r : (I → Fin n) → I → ℕ) (f : (J → Fin m) → J → ℕ),
    ∃ (X : (I → Fin n) → I → ℕ) (Z : (I → Fin n) → (J → Fin m) → J → ℕ),
      (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧ (∀ d, 0 ≤ s d) ∧ (∑ d, s d) = 1 ∧
      (∀ a, Function.Injective (r a)) ∧ (∀ d, Function.Injective (f d)) ∧
      (∀ a i, X a i = b (left i) +
        ∑ k, if r a k < r a i then q (left i) (left k) * X a k else 0) ∧
      (∀ a d j, Z a d j = b (right j) + (∑ i, q (right j) (left i) * X a i) +
        ∑ k, if f d k < f d j then q (right j) (right k) * Z a d k else 0) ∧
      (∀ i, (∑ a, p a * X a i) ≤ F (left i) S) ∧
      ∀ j, (∑ d, s d * ∑ a, p a * Z a d j) ≤ l * F (right j) univ := by
  obtain ⟨n,p,r,X,np,one,ir,lawX,costX⟩ :=
    block_forest q F symm diag mono floors left linj ∅ S (empty_subset _)
      (fun _ => notMem_empty _) inside first (fun i => b (left i)) (fun _ => pos _) (fun _ => base _)
  obtain ⟨m,s,f,Y,ns,full,ifr,lawY,costY⟩ :=
    block_forest q F symm diag mono floors right rinj S univ (subset_univ _)
      outside (fun _ => mem_univ _) last (fun j => F (right j) S)
      (fun j => (pos _).trans_le ((base _).trans (mono _ (empty_subset _)))) (fun _ => le_rfl)
  let D := fun a j => b (right j) + ∑ i, q (right j) (left i) * X a i
  let Q := fun j k => q (right j) (right k)
  obtain ⟨W,lawW,costW⟩ := cut_order p s one ns (fun a i => X a i) (fun d j => Y d j)
    (fun i => F (left i) S) (fun j => F (right j) univ) costX costY f Q
    (fun j i => q (right j) (left i)) (fun j => b (right j)) (fun j => F (right j) S)
    (by
      intro d j
      simpa only [Q,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero] using
        congrArg (Nat.cast (R := ℝ)) (lawY d j)) l nl test
  have lift (a d) := integral_load (f d) Q (D a) (W a d) (by
    intro j
    simpa only [D,Nat.cast_add,Nat.cast_sum,Nat.cast_mul] using lawW a d j)
  choose Z eq recZ using lift
  refine ⟨n,m,p,s,r,f,X,Z,np,one,ns,full,ir,ifr,lawX,recZ,costX,?_⟩
  intro j
  simp only [eq]
  exact costW j

end Graviterra.Delay
