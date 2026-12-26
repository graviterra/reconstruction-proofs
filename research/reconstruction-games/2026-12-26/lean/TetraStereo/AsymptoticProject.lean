module
public import TetraStereo.AsymptoticFormula
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Poly
variable {K : IntermediateField ℚ ℝ} {X I J : Type}

variable {F : Forms K X} [Fintype J]

/-- Extend the parameter space by a vector of real variables. -/
def extend (F : Forms K X) (J : Type) [Fintype J] : Forms K (X × (J → ℝ)) where
  Is f := ∃ (g : X → ℝ) (a : J → ℝ), F.Is g ∧ (∀ j, a j ∈ K) ∧
    ∀ p : X × (J → ℝ), f p = g p.1 + ∑ j, p.2 j * a j
  const ha := ⟨_,0,F.const ha,fun _ => zero_mem K,by simp⟩
  add := by
    rintro f g ⟨a,u,ha,hu,fa⟩ ⟨b,v,hb,hv,gb⟩
    refine ⟨_,u+v,F.add ha hb,fun j => add_mem (hu j) (hv j),fun p => ?_⟩
    dsimp;rw [fa,gb];simp only [mul_add,sum_add_distrib];ring
  mul := by
    rintro f t ht ⟨a,u,ha,hu,fa⟩
    refine ⟨_,fun j => t*u j,F.mul ht ha,fun j => mul_mem ht (hu j),fun p => ?_⟩
    dsimp;rw [fa];simp only [mul_add,mul_sum,mul_left_comm t (p.2 _)]

theorem Forms.keep {f : X → ℝ} (h : F.Is f) :
    (extend F J).Is (fun p => f p.1) :=
  ⟨_,0,h,fun _ => zero_mem K,by simp⟩

theorem Forms.coord (F : Forms K X) (j : J) :
    (extend F J).Is (fun p => p.2 j) := by
  refine ⟨_,fun l => if l = j then 1 else 0,F.const (zero_mem K),fun l => ?_,?_⟩
  · dsimp;split <;> simp
  simp [mul_ite]

theorem Test.elim {p : X × (J → ℝ) → Prop} (h : Test (extend F J) p) :
    Test F (fun x => ∃ y : J → ℝ, (∀ j, 0 ≤ y j) ∧ p (x,y)) := by
  induction h with
  | bot => simpa using (Test.bot (F:=F))
  | alt _ _ u v => simpa only [and_or_left,exists_or] using u.alt v
  | @block I _ f hf =>
    change ∀ i, ∃ (g : X → ℝ) (a : J → ℝ), F.Is g ∧ (∀ j, a j ∈ K) ∧
      ∀ p : X × (J → ℝ), f p i = g p.1 + ∑ j, p.2 j * a j at hf
    choose g a hg ha eq using hf
    let A (j : J) (i : I) := -a i j
    obtain ⟨s,hs,h⟩ := Eliminate.project_all A (K:=K) (fun j i => neg_mem (ha i j))
    have b : Test F (fun x => ∀ u ∈ s, u ⬝ᵥ (fun i => g i x) ≤ 0) := by
      apply Test.all_mem
      intro u hu
      exact Test.le (Forms.total (f:=fun x i => u i * g i x) fun i =>
        F.mul (hs u hu i) (hg i)) (F.const (zero_mem K))
    refine b.iff fun x => ?_
    rw [←h,Eliminate.possible]
    apply exists_congr
    intro y
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [eq]
    simp only [A,mul_neg,sum_neg_distrib]
    constructor <;> intro hh <;> linarith

/-- Project a finite family of real variables without sign constraints. -/
theorem Test.free {p : X → (J → ℝ) → Prop}
    (h : Test (extend (extend F J) J) (fun z => p z.1.1 (z.1.2 - z.2))) :
    Test F (fun x => ∃ y : J → ℝ, p x y) := by
  refine h.elim.elim.iff fun x => ⟨?_,?_⟩
  · rintro ⟨u,_,v,_,h⟩
    exact ⟨u-v,h⟩
  rintro ⟨y,hy⟩
  let u j := max (y j) 0
  let v j := u j - y j
  have e : u - v = y := by ext j;simp [v]
  exact ⟨u,fun j => le_max_right _ _,v,fun j => sub_nonneg.mpr (le_max_left _ _),
    (by change p x (u-v);rwa [e])⟩

end Graviterra.Poly
