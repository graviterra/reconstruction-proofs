module
public import TetraStereo.Dip
public import TetraStereo.Examples

/-!
# Graviterra · From integer score tables to the four-probe extrema
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
noncomputable section
namespace Graviterra.Four
open Finset Replication.FiniteBudget Graviterra.Uniform Graviterra.Tables

private def project (x : Pt) : Fin 4 → ℕ := ![x.a,x.b,x.c,x.d]
private def pad (x : Fin 4 → ℕ) : Pt := ⟨x 0,x 1,x 2,x 3,0,0⟩
private def mask : Pt := ⟨0,0,0,0,1,1⟩

private lemma unpad (x : Fin 4 → ℕ) : project (pad x) = x := by
  funext i
  fin_cases i <;> rfl

private lemma project_cost (x : Pt) (zero : dot mask x = 0) :
    cost (project x) = Tables.size x := by
  simp [dot,mask] at zero
  simp [cost,project,Fin.sum_univ_succ,Tables.size,dot,one,zero,add_assoc]

private lemma project_total (u x : Pt) (zero : dot mask x = 0) :
    total (fun i => (project u i : ℝ)) (project x) = (dot u x : ℝ) := by
  simp [dot,mask] at zero
  simp [total,project,Fin.sum_univ_succ,dot,zero]
  ring

private theorem lower (t : Table) (four : t.mask = mask)
    (existsMark : 0 < t.marks.length) (ok : Output t) :
    t.pairs.length ≤ J 4 t.budget := by
  let I := Fin t.pairs.length
  let rival := fun i : I => (t.pairs[i.val]?.getD (zero,zero)).1
  let g := fun (i : I) (j : Fin 4) => (project t.root j:ℝ) - project (rival i) j
  have score (x : Pt) (valid : Permitted t x) (i : I) :
      total (g i) (project x) = (dot t.root x:ℝ) - dot (rival i) x := by
    have e : dot mask x = 0 := four ▸ valid.1
    rw [←project_total t.root x e,←project_total (rival i) x e]
    simp only [total,g,mul_sub,sum_sub_distrib]
  have mem (i : I) : t.pairs[i.val]?.getD (zero,zero) ∈ t.pairs := by
    simp [i.isLt,List.getElem_mem]
  have exits : Exits t.budget g := by
    refine ⟨?_,?_,?_⟩
    · intro w
      have costEq : Tables.size (pad w.val) = cost w.val := by
        rw [←project_cost _ (by simp [mask,pad,dot]),unpad]
      have valid : Permitted t (pad w.val) :=
        ⟨by simp [four,mask,pad,dot],costEq.symm ▸ w.property.1⟩
      have cheap : Tables.size (pad w.val) ≤ t.budget := costEq.trans_le w.property.2
      have no : ¬∃ m ∈ t.marks, pad w.val = m.word := by
        rintro ⟨m,hm,e⟩
        rw [e,(ok.2.1 _ hm).2.1] at cheap
        omega
      obtain ⟨a,ha,bad⟩ := (ok.2.2 _ valid (by omega)).2 no
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
      have same : rival i = a.1 := by
        simp [rival,←hi]
      refine ⟨i,?_⟩
      rw [←unpad w.val,score _ valid,same,sub_nonpos]
      exact_mod_cast bad.le
    · intro i
      let x := (t.pairs[i.val]?.getD (zero,zero)).2
      obtain ⟨valid,budget,priv⟩ := ok.1 i.val i.isLt
      have cm : cost (project x) = Tables.size x := project_cost x (four ▸ valid.1)
      refine ⟨⟨project x,cm.symm ▸ valid.2,cm.trans_le budget⟩,?_,?_⟩
      · change total (g i) (project x) < 0
        rw [score _ valid,sub_neg, Nat.cast_lt]
        simpa [rival] using priv i.val i.isLt
      intro j ne
      change 0 < total (g j) (project x)
      rw [score _ valid,sub_pos,Nat.cast_lt]
      have diff : i.val ≠ j.val := fun h => ne (Fin.ext h.symm)
      simpa [rival,diff] using priv j.val j.isLt
    let m := t.marks[0]
    have hm : m ∈ t.marks := List.getElem_mem existsMark
    obtain ⟨valid,costM,_⟩ := ok.2.1 _ hm
    refine ⟨project m.word,(project_cost _ (four ▸ valid.1)).trans costM,?_⟩
    have all := (ok.2.2 m.word valid costM.le).1.mpr ⟨m,hm,rfl⟩
    intro i
    rw [score _ valid,sub_pos,Nat.cast_lt]
    exact all _ (mem i)
  simpa [I] using le_J g exits

/-- Integer witness tables certify every four-probe lower bound from
one to eleven copies, including both sides of both drops. -/
public theorem witnessed :
    4 ≤ J 4 1 ∧ 7 ≤ J 4 2 ∧ 12 ≤ J 4 3 ∧ 11 ≤ J 4 4 ∧
    12 ≤ J 4 5 ∧ 12 ≤ J 4 6 ∧ 13 ≤ J 4 7 ∧ 12 ≤ J 4 8 ∧
    13 ≤ J 4 9 ∧ 13 ≤ J 4 10 ∧ 13 ≤ J 4 11 := by
  exact ⟨lower budget1 rfl (by decide) budget1_verified.2.2.2.2,
    lower budget2 rfl (by decide) budget2_verified.2.2.2.2,
    lower budget3 rfl (by decide) budget3_verified.2.2.2.2,
    lower budget4 rfl (by decide) budget4_verified.2.2.2.2,
    lower budget5 rfl (by decide) budget5_verified.2.2.2.2,
    lower budget6 rfl (by decide) budget6_verified.2.2.2.2,
    lower thirteen rfl (by decide) thirteen_verified.2.2.2.2,
    lower budget8 rfl (by decide) budget8_verified.2.2.2.2,
    lower budget9 rfl (by decide) budget9_verified.2.2.2.2,
    lower budget10 rfl (by decide) budget10_verified.2.2.2.2,
    lower budget11 rfl (by decide) budget11_verified.2.2.2.2⟩

public theorem first_drop :
    J 4 3 = 12 ∧ H 4 3 = 12 ∧ J 4 4 = 11 ∧ H 4 4 = 11 := by
  have j3 := witnessed.2.2.1
  have j4 := witnessed.2.2.2.1
  have h3 := (upper 4 3).1
  have h4 := (upper 4 4).1
  have u := four_upper
  omega

#print axioms witnessed
#print axioms first_drop
end Graviterra.Four
