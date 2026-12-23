module
public import TetraStereo.First

@[expose] public section
/-!
# Graviterra · Transport without any sign restrictions on the inverse
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Cost
open Replication.FiniteBudget Graviterra.Uniform Finset
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D] {M : ℕ}

def readZ (f : D → ℝ) : (D → ℤ) →+ ℝ where
  toFun z := ∑ j, (z j : ℝ) * f j
  map_zero' := by simp
  map_add' x y := by simp [add_mul,sum_add_distrib]

theorem applyZ (f : D → ℝ) (x : D → ℕ) :
    readZ f (lift x) = total f x := by simp [readZ,lift,total]

theorem realize_row (g : (D → ℤ) →+ ℝ) :
    ∃ f : D → ℝ, ∀ x : D → ℕ, total f x = g (lift x) := by
  refine ⟨fun j => g (Pi.single j 1), fun x => ?_⟩
  conv => rhs; rw [pi_eq_sum_univ' (lift x)]
  simp only [map_sum,map_zsmul]
  simp [total,lift]

/-- For an integral inverse outside the nonnegative orthant, one
coordinate cut blocks that word and spares every nonempty image. -/
theorem sign_cut (e : (D → ℤ) ≃ₗ[ℤ] (D → ℤ)) {N : ℕ} (x : Word D N)
    (i : D) (neg : e.symm (lift x.val) i < 0) :
    ∃ f : D → ℝ, total f x.val ≤ 0 ∧
      ∀ u y, e (lift u) = lift y → 0 < cost y → 0 < total f y := by
  let g : (D → ℤ) →+ ℝ :=
    { toFun := fun z => (N:ℝ) * (e.symm z i : ℝ) + ∑ j, (z j : ℝ)
      map_zero' := by simp
      map_add' := fun z z' => by simp [mul_add,sum_add_distrib]; ring }
  obtain ⟨f,hf⟩ := realize_row g
  have value (y) : total f y = (N:ℝ) * (e.symm (lift y) i : ℝ) + cost y := by
    rw [hf]
    simp [g,lift,cost]
  refine ⟨f,?_,?_⟩
  · rw [value]
    have d : (e.symm (lift x.val) i : ℝ) ≤ -1 := by
      exact_mod_cast (show e.symm (lift x.val) i ≤ -1 by omega)
    have le : (cost x.val : ℝ) ≤ N := by exact_mod_cast x.property.2
    linarith [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) N)]
  intro u y eq hp
  rw [value,←eq,e.symm_apply_apply]
  simp only [lift,Int.cast_natCast]
  exact add_pos_of_nonneg_of_pos (by positivity) (Nat.cast_pos.mpr hp)

theorem transported [Nonempty I] {N : ℕ}
    (w : D → ℕ) (pos : ∀ i, 0 < w i)
    (e : (D → ℤ) ≃ₗ[ℤ] (D → ℤ)) (mapcost : Realizes w e)
    (h : I → D → ℝ) (v : I → Word D M)
    (strict : ∀ i j, i ≠ j → 0 < total (h i) (v j).val)
    (q : D → ℕ) (hq : win h q) (price : val w q = N + 1)
    (cheap : ∀ i, val w (v i).val < N + 1)
    (exclude : ∀ x, win h x → N + 1 ≤ val w x) :
    Fintype.card I ≤ J (Fintype.card D) N := by
  choose f image priceF using mapcost
  have legal (i) : 0 < cost (f (v i).val) ∧ cost (f (v i).val) ≤ N := by
    change 0 < size _ ∧ size _ ≤ N
    rw [priceF]
    have le : cost (v i).val ≤ val w (v i).val :=
      sum_le_sum (fun j _ => Nat.le_mul_of_pos_left _ (pos j))
    exact ⟨(v i).property.1.trans_le le,Nat.le_of_lt_succ (cheap i)⟩
  let v' i : Word D N := ⟨f (v i).val,legal i⟩
  have top : cost (f q) = N + 1 := (priceF q).trans price
  suffices cuts : Cuts v' (f q) from (certify _ _ cuts).2 top
  intro x
  by_cases zero : ∀ i, 0 ≤ e.symm (lift x.val) i
  · let u i := (e.symm (lift x.val) i).toNat
    have eq : e.symm (lift x.val) = lift u :=
      funext fun i => (Int.toNat_of_nonneg (zero i)).symm
    have fx : f u = x.val := by
      have eg : lift (f u) = lift x.val := by rw [←image,←eq,e.apply_symm_apply]
      funext i
      exact_mod_cast (show ((f u i : ℕ) : ℤ) = (x.val i : ℤ) from congrFun eg i)
    have bound : val w u ≤ N := by rw [←priceF,fx]; exact x.property.2
    obtain ⟨i,block⟩ := not_forall.mp (show ¬ win h u from fun z => by
      have := exclude u z
      omega)
    let g := (readZ (h i)).comp e.symm.toLinearMap.toAddMonoidHom
    obtain ⟨r,hr⟩ := realize_row g
    have back (y) : total r (f y) = total (h i) y := by
      rw [hr]
      change readZ (h i) (e.symm (lift (f y))) = _
      rw [←image,e.symm_apply_apply,applyZ]
    refine ⟨i,r,by rw [←fx,back];exact le_of_not_gt block,?_,?_⟩
    · intro j ne
      change 0 < total r (f _)
      rw [back]
      exact strict _ _ ne.symm
    intro _
    rw [back]
    exact hq _
  push Not at zero
  obtain ⟨i,neg⟩ := zero
  obtain ⟨r,no,yes⟩ := sign_cut e x i neg
  obtain ⟨a⟩ := (inferInstance : Nonempty I)
  exact ⟨a,r,no,fun j _ => yes _ _ (image _) (legal j).1,
    fun _ => yes _ _ (image q) (by omega)⟩

/-- A minimal premise with at least two rivals transports to any
sufficiently large next-copy exit in the same dimension. -/
theorem transport [Nontrivial I] (g : I → D → ℝ) (p : Premise M g)
    (dim : 3 ≤ Fintype.card D) :
    ∃ K : ℕ, ∀ N, K ≤ N → Fintype.card I ≤ J (Fintype.card D) N := by
  let c := (Fintype.equivFin D).symm
  let a : Fin (Fintype.card D) := ⟨0,by omega⟩
  let j : Fin (Fintype.card D) := ⟨1,by omega⟩
  let k : Fin (Fintype.card D) := ⟨2,by omega⟩
  obtain ⟨h,v,strict,late,seed⟩ := relaxed g p
  obtain ⟨L,large,_,earliest,F,live,mem,all⟩ := first h late seed
  obtain ⟨q,hq,K,steps⟩ := move F live L (by omega) (fun x hx => ((mem x).mp hx).2) all
    (c a) (c j) (c k) (c.injective.ne (by simp [a,j]))
    (c.injective.ne (by simp [a,k])) (c.injective.ne (by simp [j,k]))
  refine ⟨K,fun N big => ?_⟩
  obtain ⟨w,pos,_,⟨e,he⟩,price,old,high,unique⟩ := steps (N+1) (by omega)
  apply transported w pos e he h v strict q ((mem _).mp hq).1 price
    (fun i => old _ ((v i).property.2.trans_lt large))
  intro x winx
  rcases (earliest _ winx).eq_or_lt with eq|gt
  · by_cases same : x = q
    · rw [same,price]
    exact (unique _ ((mem _).mpr ⟨winx,eq.symm⟩) same).le
  exact (high _ gt).le

#print axioms transport
end Graviterra.Cost
