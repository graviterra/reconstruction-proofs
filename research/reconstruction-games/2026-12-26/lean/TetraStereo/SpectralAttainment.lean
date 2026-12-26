module
public import TetraStereo.SpectralGame

/-! # Graviterra. Full-degree binary endpoint games and their equalizers -/
@[expose] public section
noncomputable section
namespace Graviterra.Spectral
open Finset Absorption Absorption.Game
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {G : Game I J} {n : ℕ} {t : ℝ}

omit [Fintype I] [Fintype J] in
theorem Table.transposed (h : Table G n) : Table (transpose G) n := by
  obtain ⟨h,p,q,hpq⟩ := h
  refine ⟨fun j i => h i j,q.trans Fin.revPerm,p.trans Fin.revPerm,fun j i => ?_⟩
  change (G.loop i j ↔ (p i).rev.val+1 = (q j).rev.val) ∧
    (Win G i j ↔ (p i).rev = (q j).rev)
  rw [(hpq i j).1,(hpq i j).2,Fin.rev_inj]
  exact ⟨by simp only [Fin.val_rev]; omega,eq_comm⟩

omit [Fintype I] in
theorem Table.col (h : Table G n) (g : Endpoint n (n+1) t) :
    ∃ y : Mix J, G.colEqual y.p t := by
  obtain ⟨h,p,q,hpq⟩ := h
  let m := p.trans q.symm
  let E (j : J) := univ.filter (G.loop (m.symm j))
  have he : Shape E n (n+1) := by
    refine ⟨q,fun i j => ?_⟩
    rw [show E i = _ from rfl,mem_filter,(hpq _ _).1]
    simp only [m,Equiv.symm_trans_apply,Equiv.apply_symm_apply,Equiv.symm_symm]
    simp [show ¬n+1 ≤ (q i).val from not_le.mpr (q i).isLt,(q i).isLt]
  obtain ⟨y,hy⟩ := he.law g
  refine ⟨⟨y,fun i => (hy.pos i).le,hy.total⟩,hy.pos,fun i => ?_,fun i => ?_⟩
  · refine ⟨m i,fun hw => ?_⟩
    have he := (hpq i (m i)).1.mp hw
    simp [m] at he
  · change (∑ j, y j * G.gap t i j) = 0
    have hw : univ.filter (Win G i) = {m i} := by
      ext j
      simp only [mem_filter,mem_univ,true_and,(hpq _ _).2,mem_singleton,m,Equiv.trans_apply,
        Equiv.eq_symm_apply]
    have hc : E (m i) = univ.filter (G.loop i) := by simp [E]
    rw [win_balance h,hw,sum_singleton,hy.total,←hc]
    exact sub_eq_zero.mpr (hy.eq _)

theorem Table.equalizes (h : Table G n) (g : Endpoint n (n+1) t) : G.Equalizers t := by
  obtain ⟨x,hx⟩ := h.transposed.col g
  obtain ⟨y,hy⟩ := h.col g
  exact ⟨x.p,y.p,hx,hy⟩

def pathGame (n : ℕ) : Game (Fin (n+1)) (Fin (n+1)) where
  loop i j := j.val+1=i.val
  reward i j := if j=i then 1 else 0

theorem path_table (n : ℕ) : Table (pathGame n) n := by
  refine ⟨?_,Equiv.refl _,Equiv.refl _,fun i j => ⟨Iff.rfl,?_⟩⟩
  · intro i j _
    simp only [pathGame]
    split <;> simp
  · by_cases h : j=i
    · subst j; simp [Win,pathGame]
    · simp [Win,pathGame,h]

theorem binary_attainment (g : Endpoint n (n+1) t) :
    (minpoly ℚ t).natDegree = n+1 ∧ (minpoly ℚ (1-t)).natDegree = n+1 ∧
    Binary (pathGame n) ∧ Binary (dual (pathGame n)) ∧
    (pathGame n).StrongValue t ∧ (dual (pathGame n)).StrongValue (1-t) := by
  have h := path_table n
  have he := h.equalizes g
  have hd := (endpoint_degree g.size g.pos g.eq).1
  exact ⟨hd,(dual_degree (equalizers_degree _ he).1).trans hd,h.1,h.1.dual_ok,
    strong he,strong (dual_eq he)⟩

end Graviterra.Spectral
