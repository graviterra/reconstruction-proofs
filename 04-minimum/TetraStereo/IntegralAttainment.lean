module
public import TetraStereo.Row
public import TetraStereo.Transfer

/-!
# Graviterra · Positive integral profiles realizing an indexed construction
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A rational-linear retraction of the reals onto the rationals preserves all
active equations with rational right sides. Those equations determine a
vertex uniquely. One dilation and one translation therefore realize the
same panel on positive integer profiles.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Sweep
open Finset Graviterra.Capacity Graviterra.Facets
open scoped Classical
variable {I : Type} [Fintype I] {n : ℕ}
variable {r : ℕ → I → ℕ} {g : ℕ → ℝ} {x : I → ℝ}
set_option maxHeartbeats 900000

lemma rational_profile (rat : ∀ i ∈ range n, ∃ q : ℚ, g i = q)
    (hx : x ∈ (region n r g).extremePoints ℝ) (j : I) : ∃ q : ℚ, x j = q := by
  let L := Algebra.linearMap ℚ ℝ
  have inj : Function.Injective L := FaithfulSMul.algebraMap_injective ℚ ℝ
  obtain ⟨f,hf⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let P := L.comp f
  have fix (q : ℚ) : P (q : ℝ) = q := by
    have h : f (L q) = q := LinearMap.congr_fun hf q
    change L (f (L q)) = L q
    rw [h]
  let u (j : I) := x j - P (x j)
  have evalP (w : I → ℕ) : eval u w = eval x w - P (eval x w) := by
    unfold eval
    rw [map_sum,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    unfold u
    rw [mul_sub,← nsmul_eq_mul (w i) (x i),map_nsmul,nsmul_eq_mul,nsmul_eq_mul]
  have vanish : u = 0 := by
    apply rigid hx
    intro i hi
    obtain ⟨m,t⟩ := mem_filter.mp hi
    obtain ⟨q,e⟩ := rat i m
    rw [evalP,t,e,fix,sub_self]
  exact ⟨f (x j),sub_eq_zero.mp (congrFun vanish j)⟩

lemma clear_profiles (V : Finset (I → ℝ))
    (rat : ∀ v ∈ V, ∀ j, ∃ q : ℚ, v j = q) :
    ∃ (c : ℝ) (z : I → ℝ), 0 < c ∧ ∀ v ∈ V, ∀ j, ∃ m : ℕ, 0 < m ∧ c*v j+z j = m := by
  let J := ↥V × I
  choose q hq using fun p : J => rat p.1.val p.1.property p.2
  obtain ⟨m,hm⟩ := exists_nat_gt (∑ p, |(q p : ℝ)|)
  let t : J → ℚ := fun p => q p + m
  let d : J → ℕ := fun p => (t p).den
  let c := ∏ p, d p
  have pos : 0 < c := prod_pos (fun _ _ => Rat.den_pos _)
  have cp : (0:ℝ) < c := Nat.cast_pos.mpr pos
  refine ⟨c,fun _ => (c:ℝ)*m,cp,?_⟩
  intro v hv j
  let i : J := (⟨v,hv⟩,j)
  have value : v j = q i := hq i
  have plus : 0 < v j + (m:ℝ) := by
    have bound : |(q i : ℝ)| < m := lt_of_le_of_lt
      (single_le_sum (f := fun p => |(q p : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)) hm
    rw [value]
    linarith [(abs_lt.mp bound).1]
  have same : (t i : ℝ) = v j + m := by
    simp only [t,Rat.cast_add,Rat.cast_natCast,value]
  have den : d i ∣ c := dvd_prod_of_mem d (mem_univ i)
  obtain ⟨b,eq⟩ := den
  have a : ((t i).num : ℝ) = (d i:ℝ) * (v j + m) := by
    rw [Rat.cast_def,div_eq_iff (by exact_mod_cast (t i).den_pos.ne')] at same
    exact same.trans (mul_comm _ _)
  have clear : (c:ℝ) * v j + c*m = ↑(b * (t i).num.natAbs) := by
    rw [eq,Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast (R:=ℝ) (t i).num.natAbs,
      Int.natCast_natAbs,Int.cast_abs,a,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) plus.le)]
    ring
  refine ⟨_,?_,clear⟩
  apply (Nat.cast_pos (α:=ℝ)).mp
  rw [← clear,← mul_add]
  exact mul_pos cp plus

theorem rescale_panel (V : Finset (I → ℝ)) (H : (I → ℕ) → ℝ) (Q : Finset (I → ℕ))
    (rat : ∀ v ∈ V, ∀ j, ∃ q : ℚ, v j = q)
    (data : covers H Set.univ V)
    (ha : ∀ a ∈ V, ∃ w, strictAt V a w ∧ ∀ j, 0 < w j) (full : CompletePanel H Q) :
    ∃ (A : Finset (I → ℝ)) (G : (I → ℕ) → ℝ), A.card = V.card ∧ covers G Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ CompletePanel G Q ∧
      ∀ a ∈ A, ∀ j, ∃ m : ℕ, 0 < m ∧ a j = m := by
  obtain ⟨c,z,pos,clear⟩ := clear_profiles V rat
  let f := fun v : I → ℝ => c • v + z
  let inv := fun x : I → ℝ => c⁻¹ • (x-z)
  have left (v) : inv (f v) = v := by
    simp only [inv,f,add_sub_cancel_right,inv_smul_smul₀ pos.ne']
  have right (x) : f (inv x) = x := by
    simp only [inv,f,smul_inv_smul₀ pos.ne',sub_add_cancel]
  have inj : Function.Injective f := Function.LeftInverse.injective left
  let A := V.image f
  let G := fun w => c * H w + eval z w
  have val (v w) : eval (f v) w = c * eval v w + eval z w := by
    simp only [eval,f,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have iff (v w) : eval (f v) w ≤ G w ↔ eval v w ≤ H w := by
    simp only [G,val,add_le_add_iff_right,mul_le_mul_iff_right₀ pos]
  refine ⟨A,G,card_image_of_injective _ inj,⟨?_,?_⟩,?_,?_,?_⟩
  · intro a h w hw
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    exact (iff v w).mpr (data.1 v m w hw)
  · intro w hw
    obtain ⟨v,m,t⟩ := data.2 w hw
    exact ⟨f v,mem_image_of_mem f m,by rw [val,t]⟩
  · intro a h
    obtain ⟨v,m,rfl⟩ := mem_image.mp h
    obtain ⟨w,strict,plus⟩ := ha v m
    refine ⟨w,?_,plus⟩
    intro b hb ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    rw [val,val]
    exact add_lt_add_left (mul_lt_mul_of_pos_left (strict u hu (fun e => ne (congrArg f e))) pos) _
  · intro x hx p
    have h : ∀ w ∈ Q, eval (inv x) w ≤ H w := by
      intro w hw
      apply (iff _ _).mp
      rw [right]
      exact hx w hw
    exact right x ▸ (iff (inv x) p).mpr (full _ h p)
  intro a h j
  obtain ⟨v,m,rfl⟩ := mem_image.mp h
  exact clear v m j

end Graviterra.Sweep

namespace Graviterra.Facets
open Finset Graviterra.Capacity
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D] {k p : ℕ}

theorem whole_basis (V : Finset (I → ℝ)) (H : (I → ℕ) → ℝ) (E : Finset (I → ℕ))
    (data : covers H Set.univ V)
    (ha : ∀ a ∈ V, ∃ w, strictAt V a w ∧ ∀ j, 0 < w j) (full : CompletePanel H E)
    (rat : ∀ a ∈ V, ∀ j, ∃ q : ℚ, a j = q) :
    ∃ (A : Finset (I → ℝ)) (G : (I → ℕ) → ℝ), A.card = V.card ∧ covers G Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ CompletePanel G E ∧
      ∀ a ∈ A, ∀ j, ∃ n : ℕ, a j = n := by
  obtain ⟨A,G,size,tot,irr,panel,whole⟩ := Sweep.rescale_panel V H E rat data ha full
  refine ⟨A,G,size,tot,irr,panel,?_⟩
  intro a h j
  obtain ⟨m,_,eq⟩ := whole a h j
  exact ⟨m,eq⟩

theorem transfer_whole (e : Fintype.card I = Fintype.card D)
    (V : Finset (I → ℝ)) (H : (I → ℕ) → ℝ) (E : Finset (I → ℕ))
    (size : V.card = k) (data : covers H Set.univ V)
    (ha : ∀ a ∈ V, ∃ w, strictAt V a w ∧ ∀ j, 0 < w j) (full : CompletePanel H E)
    (le : E.card ≤ p) (whole : ∀ a ∈ V, ∀ j, ∃ n : ℕ, a j = n) :
    ∃ (A : Finset (D → ℝ)) (G : (D → ℕ) → ℝ) (Q : Finset (D → ℕ)),
      A.card = k ∧ covers G Set.univ A ∧
      (∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) ∧ CompletePanel G Q ∧ Q.card ≤ p ∧
      ∀ a ∈ A, ∀ j, ∃ n : ℕ, a j = n := by
  let σ := Fintype.equivOfCardEq e
  let f := fun x : I → ℝ => x ∘ σ.symm
  let h := fun w : I → ℕ => w ∘ σ.symm
  let A := V.image f
  let G := fun w : D → ℕ => H (w ∘ σ)
  let Q := E.image h
  have back (x : D → ℝ) : f (x ∘ σ) = x := by ext j;simp [f]
  have same (w) : h w ∘ σ = w := by ext j;simp [h]
  have inj : Function.Injective f := by
    intro x y t
    ext j
    simpa only [f,Function.comp_apply,Equiv.symm_apply_apply] using congrFun t (σ j)
  have val (x : I → ℝ) (w : D → ℕ) : eval (f x) w = eval x (w ∘ σ) := by
    unfold eval
    rw [← Equiv.sum_comp σ]
    simp [f]
  refine ⟨A,G,Q,(card_image_of_injective _ inj).trans size,⟨?_,?_⟩,?_,?_,card_image_le.trans le,?_⟩
  · intro a m w _
    obtain ⟨x,mx,rfl⟩ := mem_image.mp m
    rw [val]
    exact data.1 x mx _ trivial
  · intro w _
    obtain ⟨x,mx,t⟩ := data.2 (w ∘ σ) trivial
    exact ⟨_,mem_image_of_mem f mx,(val x w).trans t⟩
  · intro a m
    obtain ⟨x,mx,rfl⟩ := mem_image.mp m
    obtain ⟨w,strict,plus⟩ := ha x mx
    refine ⟨h w,?_,fun j => plus (σ.symm j)⟩
    intro y my ne
    obtain ⟨v,mv,rfl⟩ := mem_image.mp my
    rw [val,val,same]
    exact strict v mv (fun t => ne (congrArg f t))
  · intro x hx w
    have ok : ∀ v ∈ E, eval (x ∘ σ) v ≤ H v := by
      intro v mv
      have cap := hx (h v) (mem_image_of_mem h mv)
      unfold G at cap
      rw [← back x,val,same] at cap
      exact cap
    exact (show eval x w = eval (x ∘ σ) (w ∘ σ) by
      rw [← val,back]).trans_le (full _ ok _)

  intro a m j
  obtain ⟨v,mv,rfl⟩ := mem_image.mp m
  exact whole v mv (σ.symm j)

end Graviterra.Facets
end
