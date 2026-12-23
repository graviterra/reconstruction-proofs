module
public import TetraStereo.Move
public import TetraStereo.Uniform

@[expose] public section
/-!
# Graviterra · The first layer for a relaxed premise
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Cost
open Replication.FiniteBudget Graviterra.Uniform Finset
open scoped Classical

variable {I D : Type} [Fintype I] [Fintype D] {M : ℕ}

omit [Fintype I] in
theorem minimal_avg (g : I → D → ℝ) (p : Premise M g) :
    Minimal (avg (N := M) g) := by
  constructor
  · intro w h
    obtain ⟨i,le⟩ := p.1 w
    exact le.not_gt ((div_pos_iff_of_pos_right (pos_cost w)).mp (h i))
  intro i
  obtain ⟨w,win⟩ := p.2 i
  exact ⟨w,fun j hj => div_pos (win j hj) (pos_cost w)⟩

def win (h : I → D → ℝ) (x : D → ℕ) := ∀ i, 0 < total (h i) x

theorem relaxed [Nontrivial I] (g : I → D → ℝ) (p : Premise M g) :
    ∃ (h : I → D → ℝ) (v : I → Word D M),
      (∀ i j, i ≠ j → 0 < total (h i) (v j).val) ∧
      (∀ x, win h x → M < cost x) ∧
      ∃ y, win h y ∧ cost y ≤ M + M := by
  obtain ⟨b,_,no,exist⟩ := contacts (minimal_avg g p)
  choose v hv using exist
  let h i j := g i j - b i
  have value (i) (w : Word D M) :
      total (h i) w.val = (avg g i w - b i) * (cost w.val : ℝ) := by
    rw [avg,sub_mul,div_mul_cancel₀ _ (pos_cost w).ne',mul_comm (b i)]
    simp [h,total,mul_sub,sum_sub_distrib,←sum_mul,cost]
  have strict (i j) (ne : i ≠ j) : 0 < total (h i) (v j).val := by
    rw [value]
    exact mul_pos (sub_pos.mpr ((hv j).2 i ne)) (pos_cost _)
  have own (i) : total (h i) (v i).val = 0 := by rw [value,(hv i).1,sub_self,zero_mul]
  refine ⟨h,v,strict,?_,?_⟩
  · intro x good
    have pos : 0 < cost x := by
      by_contra! bad
      have e : x = 0 := funext fun i => Nat.eq_zero_of_le_zero ((part x i).trans bad)
      obtain ⟨i⟩ := (inferInstance : Nonempty I)
      have t := good i
      simp [e,total] at t
    by_contra! cheap
    let w : Word D M := ⟨x,pos,cheap⟩
    apply no w
    intro i
    have a : 0 < total (h i) w.val := good i
    rw [value] at a
    exact sub_pos.mp ((mul_pos_iff_of_pos_right (pos_cost w)).mp a)
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  refine ⟨fun k => (v i).val k + (v j).val k,?_,?_⟩
  · intro k
    have eq : total (h k) (fun l => (v i).val l + (v j).val l) =
        total (h k) (v i).val + total (h k) (v j).val := by
      simp [total,add_mul,sum_add_distrib]
    rw [eq]
    by_cases ki : k = i
    · subst k; rw [own,zero_add]; exact strict _ _ ne
    by_cases kj : k = j
    · subst k; rw [own,add_zero]; exact strict _ _ ki
    exact add_pos (strict _ _ ki) (strict _ _ kj)
  simp only [cost,sum_add_distrib]
  exact Nat.add_le_add (v i).property.2 (v j).property.2

omit [Fintype I] in
theorem first (h : I → D → ℝ) (late : ∀ x, win h x → M < cost x)
    (seed : ∃ y, win h y ∧ cost y ≤ M+M) :
    ∃ L, M < L ∧ L ≤ M + M ∧ (∀ x, win h x → L ≤ cost x) ∧
    ∃ F : Finset (D → ℕ), F.Nonempty ∧ (∀ x, x ∈ F ↔ win h x ∧ cost x = L) ∧
      ∀ x ∈ F, primitive x := by
  obtain ⟨y,hy,cap⟩ := seed
  let P := fun t => ∃ x, win h x ∧ cost x = t
  have ex : ∃ t, P t := ⟨_,y,hy,rfl⟩
  let L := Nat.find ex
  obtain ⟨q,hq,e⟩ := show P L from Nat.find_spec ex
  have earliest (x) (hx : win h x) : L ≤ cost x := Nat.find_min' ex ⟨x,hx,rfl⟩
  have big : M < L := (late q hq).trans_eq e
  let F := ((univ : Finset (Word D L)).image (fun x : Word D L => x.val)).filter (fun x => win h x ∧ cost x = L)
  have mem (x) : x ∈ F ↔ win h x ∧ cost x = L := by
    refine ⟨fun z => (mem_filter.mp z).2, fun z => mem_filter.mpr ⟨?_,z⟩⟩
    exact mem_image.mpr ⟨⟨x,by omega,by omega⟩,mem_univ _,rfl⟩
  refine ⟨L,big,(earliest _ hy).trans cap,earliest,F,⟨q,(mem q).mpr ⟨hq,e⟩⟩,mem,?_⟩
  intro x hx p prime all
  obtain ⟨strict,top⟩ := (mem x).mp hx
  let z i := x i / p
  have scaled : x = fun i => p * z i := funext fun i => (Nat.mul_div_cancel' (all i)).symm
  have eqCost : cost x = p * cost z := by
    conv => lhs; rw [scaled]
    simp [cost,mul_sum]
  have wz : win h z := by
    intro i
    have scale : total (h i) x = (p:ℝ) * total (h i) z := by
      conv => lhs; rw [scaled]
      simp [total,mul_sum,mul_assoc]
    have positive := strict i
    rw [scale] at positive
    exact (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr prime.pos)).mp positive
  have d := Nat.mul_le_mul prime.two_le (earliest _ wz)
  omega

#print axioms first
end Graviterra.Cost
