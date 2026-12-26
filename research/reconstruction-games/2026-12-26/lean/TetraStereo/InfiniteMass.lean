module
public import TetraStereo.InfiniteMixed
/-! # Graviterra · Layer mass inequalities and the integer penultimate bottleneck

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth.Mixed
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {d m n : ℕ} {S : Finset I} {h : I → ℕ} {v : J → ℕ}

variable [Fintype I] [Fintype J] {r : ℝ} {x : J → ℕ} {y : J → ℝ}

def layer (v : J → ℕ) (y : J → ℝ) (t : ℕ) :=
  ∑ j, if v j = t then y j else 0

omit [Fintype I] in
theorem gain_eq (i : I) (le : ∀ j, i ∈ P j → v j ≤ n) :
    gainAt P v y i 0 n = ∑ j, if i ∈ P j ∧ v j = n then y j else 0 := by
  apply sum_congr rfl
  intro j _
  by_cases e : i ∈ P j
  · rcases (le j e).eq_or_lt with he|he
    · simp [e,he]
    · simp [e,he.ne,show n-v j ≠ 0 by omega]
  · simp [e]

theorem row_mass (g : Graded P N univ p h v) (hy : Program P N h v y) (i) :
    demand h 0 i + (∑ j, if i ∈ N j ∧ v j = h i-1 then y j else 0) ≤ layer v y (h i) := by
  have h₁ := hy.feasible i
  rw [margin,gain_eq _ (g.gain _ (mem_univ _)),gain_eq i
    (show ∀ j, i ∈ N j → v j ≤ h i-1 from fun j hj => by
      have := g.loss _ (mem_univ _) _ hj;omega)] at h₁
  apply (le_sub_iff_add_le.mp h₁).trans
  apply sum_le_sum
  intro j _
  by_cases e : i ∈ P j <;> by_cases e' : v j = h i <;> simp [e,e',hy.nn]

theorem transfers (g : Graded P N univ p h v) (hy : Program P N h v y) (hn : n < p.length) :
    layer v y n ≤ ((univ.filter fun i => h i = n+1).card:ℝ) * layer v y (n+1) := by
  let S := univ.filter fun i => h i=n+1
  let z i j := if i ∈ N j ∧ v j = n then y j else 0
  have nn (i j) : 0 ≤ z i j := by unfold z; split;exact hy.nn _;exact le_rfl
  have he (j) : (if v j = n then y j else 0) ≤ ∑ i ∈ S, z i j := by
    split
    · rename_i e
      obtain ⟨i,_,hi,h'⟩ := g.back j (by omega)
      apply le_trans _ (single_le_sum (s:=S) (fun i _ => nn i j)
        (show i ∈ S from mem_filter.mpr ⟨mem_univ _,by omega⟩))
      simp [z,h',e]
    · exact sum_nonneg fun _ _ => nn _ _
  have hu (i) (hi : i ∈ S) : ∑ j, z i j ≤ layer v y (n+1) := by
    have hm := row_mass g hy i
    rw [(mem_filter.mp hi).2,Nat.add_sub_cancel] at hm
    exact le_trans (le_add_of_nonneg_left (by unfold demand;positivity)) hm
  apply (sum_le_sum (s:=univ) (fun j _ => he j)).trans
  rw [sum_comm]
  simpa [S] using sum_le_sum hu

theorem penultimate (g : Graded P N univ p h v) (hy : Program P N h v y)
    (H : Profile P N univ p) (hd : 2 ≤ p.length) : 1 ≤ layer v y 2 := by
  have hn : p.length-1 < p.length := by omega
  have hh := g.width 1 zero_lt_one (by omega)
  rw [List.getElem?_eq_getElem hn,Option.getD_some] at hh
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le ((card H).2 _ (List.getElem_mem hn)) hh.ge)
  have he := (mem_filter.mp hi).2
  have hl := row_mass g hy i
  have hl' : 1 ≤ layer v y 1 := by
    rw [he] at hl
    have h₁ : demand h 0 i = 1 := by simp [demand,he]
    rw [h₁] at hl
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun j _ => by
      split;exact hy.nn _;exact le_rfl)) hl
  obtain ⟨j,hj⟩ : ∃ j, 0 < (if v j = 1 then y j else 0) := by
    by_contra! h'
    exact (zero_lt_one.trans_le hl').not_ge (sum_nonpos fun i _ => h' i)
  have hv : v j = 1 := by by_contra e;simp [e] at hj
  rw [ite_eq_left hv] at hj
  obtain ⟨a,_,ha,hm⟩ := g.back j (by omega)
  have hb := row_mass g hy a
  rw [ha,hv] at hb
  obtain ⟨n,hn'⟩ := hy.integral j hv
  have hh' : 1 ≤ y j := by
    rw [hn'] at hj ⊢
    exact_mod_cast (show 1 ≤ n from Nat.cast_pos.mp hj)
  apply le_trans _ hb
  apply le_trans _ (le_add_of_nonneg_left (by unfold demand;positivity))
  apply le_trans _ (single_le_sum (s:=univ)
    (f:=fun k => if a ∈ N k ∧ v k = 1+1-1 then y k else 0)
    (fun k _ => by split;exact hy.nn _;exact le_rfl) (mem_univ j))
  simpa [hm,hv] using hh'

theorem level_bound (g : Graded P N univ p h v) (hy : Program P N h v y) (hn : n ≤ p.length) :
    layer v y (p.length-n) ≤ ((p.take n).prod:ℝ)*charge v p.length 0 y := by
  induction n with
  | zero =>
    simp only [List.take_zero,List.prod_nil,Nat.cast_one,one_mul,Nat.sub_zero]
    apply sum_le_sum
    intro j _
    rcases (g.bound j).eq_or_lt with e|e
    · simp [e]
    · simp [e.ne,show p.length-v j ≠ 0 by omega]
  | succ n ih =>
    have ht : p.length-(n+1) < p.length := by omega
    have H := transfers g hy ht
    rw [show p.length-(n+1)+1 = p.length-n by omega,
      g.width _ (by omega) (by omega),show p.length-(p.length-n)=n by omega,
      List.getElem?_eq_getElem hn,Option.getD_some] at H
    rw [List.prod_take_succ _ _ hn,Nat.cast_mul,mul_comm _ (p[n]:ℝ),mul_assoc]
    exact H.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))

end Graviterra.Capped.Depth.Mixed
