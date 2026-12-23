module
public import TetraStereo.Reflect
public import TetraStereo.LevelParity

@[expose] public section
/-!
# Graviterra · Excluding six contacts in two consecutive lattice planes
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Frontier
open Finset
open Replication.FiniteBudget Graviterra.Criterion
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D]
variable {N : ℕ} {w : I → D → ℕ} {q : D → ℕ}
set_option maxHeartbeats 900000

def TwoLevels {D : Type} [Fintype D] (A : Set (D → ℕ)) :=
  ∃ h : D → ℤ, h ≠ 0 ∧ ∀ x ∈ A, total (fun j => (h j:ℝ)) x = 0 ∨ total (fun j => (h j:ℝ)) x = 1

theorem no_width (d : Fintype.card D = 3) (n : Fintype.card I = 6) (cfg : Config N w q) :
    ¬ TwoLevels (Graviterra.Criterion.D w q) := by
  rintro ⟨h,hn,level⟩
  obtain ⟨g,z,cross,_⟩ := cfg.2.2.2.2
  let t := evalF (fun j => (h j:ℝ))
  let v (i : I) := counts (w i)
  let f (i : I) := evalF (g i)
  have low (a : Fin 3 → I) (inj : Function.Injective a) :
      ∃ i, total (fun j => (h j:ℝ)) (w (a i)) ≠ 0 := by
    by_contra! zero
    have ht (i : Fin 3) : t (v (a i)) = 0 := zero i
    apply hn
    funext j
    obtain ⟨b,c,e,eq⟩ := triangle d (v ∘ a) (f ∘ a) (fun _ => z _)
      (fun _ _ ne => cross _ _ (fun e => ne (inj e))) (Pi.single j 1)
    have val := congrArg t eq
    simp only [map_add,map_smul,Function.comp_apply,ht,smul_zero,add_zero] at val
    have hj : t (Pi.single j 1) = (h j:ℝ) := by
      change ∑ k, Pi.single (M:=fun _ => ℝ) j 1 k * (h k:ℝ) = _
      simp [Pi.single_apply]
    rw [hj] at val
    exact_mod_cast val.symm
  obtain ⟨a,b,inj,up,lo,even⟩ := upper_four d n cfg h level low
  have top (i : Fin 4) : t (v (a i)) = 1 := up i
  have bot : t (v b) = 0 := lo
  have good (i : Fin 4) : 0 < f (a i) (v b) := by
    apply cross
    intro e
    have := top i
    rw [e,bot] at this
    exact zero_ne_one this
  obtain ⟨i,l,ne,eq⟩ := opposite d cfg z cross a t top even
  obtain ⟨k,r,ik,ir,lk,lr,kr⟩ : ∃ k r : Fin 4, i ≠ k ∧ i ≠ r ∧ l ≠ k ∧ l ≠ r ∧ k ≠ r :=
    (by decide : ∀ i l : Fin 4, i ≠ l → ∃ k r : Fin 4, i ≠ k ∧ i ≠ r ∧ l ≠ k ∧ l ≠ r ∧ k ≠ r) i l ne
  have e : v (a i) + v (a l) = v (a k) + v (a r) := by
    have u : ({i,l,k,r} : Finset (Fin 4)) = univ := by
      apply eq_univ_of_card
      simp [ne,ik,ir,lk,lr,kr]
    change (2:ℕ) • v (a l) + (2:ℕ) • v (a i) = ∑ x, v (a x) at eq
    rw [←u] at eq
    simp only [two_smul,sum_insert (by simp [ne,ik,ir] : i ∉ ({l,k,r} : Finset (Fin 4))),
      sum_insert (by simp [lk,lr] : l ∉ ({k,r} : Finset (Fin 4))),
      sum_insert (by simp [kr] : k ∉ ({r} : Finset (Fin 4))),sum_singleton] at eq
    apply add_left_cancel (a := v (a i) + v (a l))
    calc
      _ = v (a l) + v (a l) + (v (a i)+v (a i)) := by abel
      _ = _ := by rw [eq]; abel
  exact no_parallel d (v ∘ a) (f ∘ a) (fun _ => z _)
    (fun _ _ ne => cross _ _ (fun e => ne (inj e))) (v b) good t top bot
    i l k r ne ik ir lk lr kr e

def AllVertices {D : Type} [Fintype D] (A : Set (D → ℕ)) :=
  ∀ x ∈ A, ∃ f : D → ℝ, ∀ y ∈ A, y ≠ x → total f x < total f y

theorem vertices (cfg : Config N w q) : AllVertices (Graviterra.Criterion.D w q) := by
  obtain ⟨old,later,_,_,g,z,cross,win⟩ := cfg
  rintro x (rfl|rfl|⟨i,rfl⟩)
  · refine ⟨fun _ => 1,?_⟩
    rintro y (rfl|rfl|⟨i,rfl⟩) ne
    · contradiction
    · have p : 0 < cost y := by omega
      simpa [cost,total] using (Nat.cast_pos (α:=ℝ)).mpr p
    simpa [cost,total] using (Nat.cast_pos (α:=ℝ)).mpr (old i).1
  · refine ⟨fun _ => -1,?_⟩
    intro y hy ne
    rw [total_neg_one,total_neg_one,neg_lt_neg_iff]
    have lt : cost y < cost x := by
      rcases hy with rfl|rfl|⟨i,rfl⟩
      · simpa [cost] using (Nat.zero_le N).trans_lt later
      · contradiction
      exact (old i).2.trans_lt later
    exact_mod_cast lt
  let r := fun x => (cost x : ℝ)/total (g i) x
  obtain ⟨M,hM⟩ := ((finD w q).image r).bddAbove
  refine ⟨fun j => M*g i j - 1,?_⟩
  have e (x : D → ℕ) :
      total (fun j => M*g i j - 1) x = M * total (g i) x - cost x := by
    rw [total_shift,one_mul,sub_left_inj]
    simp only [total,Finset.mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  intro y hy ne
  have pos : (0:ℝ) < cost (w i) := by exact_mod_cast (old i).1
  rw [e,e,z,mul_zero]
  by_cases zero : y = 0
  · subst y; simp [total,cost] at pos ⊢; linarith
  have gt : 0 < total (g i) y := by
    rcases hy with ey|rfl|⟨j,rfl⟩
    · contradiction
    · exact win i
    exact cross i j (fun e => ne (e ▸ rfl))
  have b : r y ≤ M := hM ⟨y,hy,rfl⟩
  linarith only [(div_le_iff₀ gt).mp b,pos]

/-- External geometric input, restricted to the origin-containing case.
Every lattice point in the hull lies in the nonnegative orthant. -/
def WidthThree :=
  ∀ (D : Type) [Fintype D], Fintype.card D = 3 → ∀ A : Set (D → ℕ),
    A.Finite → 0 ∈ A → AllVertices A →
    (∀ x, counts x ∈ convexHull ℝ (counts '' A) → x ∈ A) → TwoLevels A

theorem three_upper (width : WidthThree) (N : ℕ) :
    Graviterra.Uniform.H 3 N ≤ 5 := by
  have b := (upper_limit (d:=3) (by decide) N).2
  by_contra! high
  have eq : Graviterra.Uniform.H 3 N = 2^3-2 := by omega
  obtain ⟨I,D,_,_,v,x,d,n,g,_⟩ := (H_iff 3 N (by decide)).mp eq
  have cfg := primal_iff.mpr g
  exact no_width d (by omega) cfg (width D d _ (finD v x) (Or.inl rfl)
    (vertices cfg) g.2.2.2.1)

#print axioms no_width
#print axioms three_upper
end Graviterra.Frontier

