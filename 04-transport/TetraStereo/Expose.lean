module
public import TetraStereo.Cost

@[expose] public section
/-!
# Graviterra · Selecting and exposing a primitive first count
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
namespace Graviterra.Cost

open Finset
variable {J : Type} [Fintype J] [DecidableEq J]

/-- Break ties at one coordinate at a time, ignoring the redundant last one. -/
theorem expose (F : Finset (J → ℕ)) (live : F.Nonempty) (L : ℕ)
    (level : ∀ x ∈ F, size x = L) (a j : J) (aj : a ≠ j) :
    ∃ q ∈ F, ∃ v : J → ℕ, v j = 0 ∧ 0 < v a ∧
      ∀ x ∈ F, x ≠ q → val v q < val v x := by
  have choose (S : Finset J) (avoid : j ∉ S) :
      ∃ q ∈ F, ∃ v : J → ℕ, v j = 0 ∧ 0 < v a ∧
      (∀ x ∈ F, val v q ≤ val v x) ∧
      (∀ x ∈ F, val v q = val v x → ∀ i ∈ S, x i = q i) := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨q,hq,low⟩ := exists_min_image F (val (unit a)) live
      exact ⟨q,hq,unit a,by simp [unit,aj.symm],by simp [unit],low,by simp⟩
    | @insert i S fresh ih =>
      obtain ⟨q,hq,v,vj,va,low,fixed⟩ := ih (fun e => avoid (mem_insert_of_mem e))
      let w k := (L+1)*v k + unit i k
      have eval (x) : val w x = (L+1)*val v x + x i := by
        unfold w
        rw [value_add,value_scale,value_unit]
      have old (x) (hx : x ∈ F) (small : val w x ≤ val w q) : val v q = val v x := by
        apply (low _ hx).antisymm
        by_contra! big
        have gap := Nat.mul_le_mul_left (L+1) (show val v q + 1 ≤ val v x from big)
        rw [mul_add,mul_one] at gap
        rw [eval,eval] at small
        have lim := (part q i).trans_eq (level _ hq)
        omega
      obtain ⟨r,hr,minimal⟩ := exists_min_image F (val w) live
      have neq : j ≠ i := fun e => avoid (by simp [e])
      have agree := old _ hr (minimal _ hq)
      refine ⟨r,hr,w,by simp [w,vj,unit,neq],
        Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) va) _,minimal,?_⟩
      intro x hx eq k hk
      have agrees := old _ hx (eq.symm.le.trans (minimal _ hq))
      rcases mem_insert.mp hk with rfl|hk
      · rw [eval,eval,←agrees,←agree] at eq
        omega
      exact (fixed _ hx agrees _ hk).trans (fixed _ hr agree _ hk).symm
  obtain ⟨q,hq,v,vj,va,low,fixed⟩ := choose (univ.erase j) (notMem_erase _ _)
  refine ⟨q,hq,v,vj,va,fun x hx ne => (low _ hx).lt_of_ne ?_⟩
  intro e
  apply ne
  have rest := sum_congr rfl (fun i hi => fixed _ hx e i hi)
  have sum : size x = size q := (level _ hx).trans (level _ hq).symm
  unfold size at sum
  rw [←add_sum_erase univ _ (mem_univ j),rest,←add_sum_erase univ q (mem_univ j)] at sum
  funext i
  by_cases t : i = j
  · rw [t]; exact Nat.add_right_cancel sum
  exact fixed _ hx e _ (mem_erase.mpr ⟨t,mem_univ _⟩)

/-- Restore the strict minimizer after changing residues to make its
pairing and a prescribed entry both coprime to the layer. -/
theorem prime_exposure (F : Finset (J → ℕ)) (live : F.Nonempty) (L : ℕ) (pos : 0 < L)
    (level : ∀ x ∈ F, size x = L) (all : ∀ x ∈ F, primitive x)
    (a j : J) (aj : a ≠ j) :
    ∃ q ∈ F, ∃ v : J → ℕ, v j = 0 ∧ 0 < v a ∧ Nat.Coprime L (v a * val v q) ∧
      ∀ x ∈ F, x ≠ q → val v q < val v x := by
  obtain ⟨q,hq,v,vj,_,lowest⟩ := expose F live L level a j aj
  have hqL := level _ hq
  obtain ⟨s,sj,sa,unitS⟩ := perturb q (all _ hq) (by omega) a j aj
  let m := (val s q + 1) * L
  let w i := s i + m * v i
  have value (x) : val w x = val s x + m * val v x := by
    unfold w
    rw [value_add,value_scale]
  refine ⟨q,hq,w,by simp [w,sj,vj],by simp [w,sa],?_,?_⟩
  · rw [hqL] at unitS
    have base : L ∣ m := dvd_mul_left ..
    apply Nat.Coprime.mul_right
    · apply Nat.coprime_of_dvd
      intro p hp d
      unfold w
      rw [sa,←Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (d.trans base) _)]
      exact hp.not_dvd_one
    apply Nat.coprime_of_dvd
    intro p hp d
    rw [value,←Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (d.trans base) _)]
    exact hp.not_dvd_one ∘ (fun h => Nat.dvd_gcd d h |>.trans (dvd_of_eq unitS))
  intro x hx ne
  have gap := Nat.mul_le_mul_left m (show val v q + 1 ≤ val v x from lowest _ hx ne)
  have big : val s q + 1 ≤ m := Nat.le_mul_of_pos_right _ pos
  rw [mul_add,mul_one] at gap
  rw [value,value]
  omega

#print axioms prime_exposure
end Graviterra.Cost
