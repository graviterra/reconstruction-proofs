module
public import TetraStereo.Slice
public import TetraStereo.Row

/-!
# Graviterra · Counting vertices in a projective slice
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

General position forces each slice vertex to have exactly d tight
constraints. Adjoining one more row shows that the normalized solution
of those d equalities is unique. Its tight set therefore supplies an
inverse to the map from normalized rays to vertices.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Sweep
open Finset Module Graviterra.Capacity
open scoped Classical
variable {D : Finset ℕ} {n d : ℕ} {b : ℕ → ↥D → ℤ} {j : ↥D} {w : Rest j → ℕ}
set_option maxHeartbeats 1600000

private lemma val_diff (b : ℕ → ↥D → ℤ) (s t : ↥D → ℝ) (a c : ℝ) (i : ℕ) :
    valD b (a • s - c • t) i = a * valD b s i - c * valD b t i := by
  simp only [valD,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

private lemma slice_unique (hn : d+1 ≤ n)
    (gp : ∀ T ⊆ range n, T.card = d+1 → ∀ x, (∀ i ∈ T, valD b x i = 0) → x = 0)
    {S : Finset ℕ} (sub : S ⊆ range n) (size : S.card = d)
    {x y : Rest j → ℝ} (hx : ∀ i ∈ S, valD b (liftAt j w x) i = 0)
    (hy : ∀ i ∈ S, valD b (liftAt j w y) i = 0) : x = y := by
  obtain ⟨i,hi,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (range n).card by rw [card_range,size];omega)
  have kernel := gp (insert i S) (insert_subset hi sub) (by rw [card_insert_of_notMem miss,size])
  let a := valD b (liftAt j w y) i
  let c := valD b (liftAt j w x) i
  have nz : c ≠ 0 := by
    intro h
    have z : liftAt j w x = 0 := by
      apply kernel
      intro t ht
      rcases mem_insert.mp ht with rfl|m
      · exact h
      exact hx _ m
    have bad := elev_lift w x
    simp [z,elev] at bad
  have same : a • liftAt j w x = c • liftAt j w y := by
    apply sub_eq_zero.mp
    apply kernel
    intro t ht
    rw [val_diff]
    rcases mem_insert.mp ht with rfl|m
    · exact sub_eq_zero.mpr (mul_comm _ _)
    rw [hx _ m,hy _ m,mul_zero,mul_zero,sub_zero]
  have eq : a = c := by
    have h := congrArg (elev j w) same
    simpa only [elev_scale,elev_lift,mul_one] using h
  rw [eq] at same
  have lifts : liftAt j w x = liftAt j w y := by
    simpa only [inv_smul_smul₀ nz] using congrArg (fun s : ↥D → ℝ => c⁻¹ • s) same
  ext t
  exact neg_injective (by rw [← lift_rest w x,← lift_rest w y,lifts])

theorem count_slice (hd : D.card = d+1) (hn : d+1 ≤ n)
    (gp : ∀ T ⊆ range n, T.card = d+1 → ∀ x, (∀ i ∈ T, valD b x i = 0) → x = 0)
    (ok : ∀ i ∈ range n, ∀ t : Rest j, 0 ≤ b i t.val + (w t : ℤ)*b i j)
    (U : Finset (Finset ℕ))
    (spec : ∀ S, S ∈ U ↔ S ⊆ range n ∧ S.card = d ∧ ∃ s, elev j w s = 1 ∧
      (∀ i ∈ S, valD b s i = 0) ∧ ∀ i ∈ range n, i ∉ S → 0 < valD b s i) :
    ∃ V : Finset (Rest j → ℝ), V.card = U.card ∧
      (V : Set (Rest j → ℝ)) = (region n (chartRow b j w) (rhs b j)).extremePoints ℝ := by
  let X := region n (chartRow b j w) (rhs b j)
  let F := tight n (chartRow b j w) (rhs b j)
  have size : Fintype.card (Rest j) = d := by
    unfold Rest
    rw [Fintype.card_subtype_compl fun t : ↥D => t = j,Fintype.card_subtype_eq,Fintype.card_coe,hd]
    omega
  have sub (x : Rest j → ℝ) : F x ⊆ range n := filter_subset _ _
  have zero (x) (i) (hi : i ∈ F x) : valD b (liftAt j w x) i = 0 := by
    obtain ⟨m,e⟩ := mem_filter.mp hi
    rw [val_lift i (ok i m),e,sub_self]
  have equal (x y : Rest j → ℝ) (h : (F x).card = d) (inc : F x ⊆ F y) : x = y :=
    slice_unique (w := w) hn gp (sub x) h (zero x) (fun i hi => zero y i (inc hi))
  have image (x) (hx : x ∈ X.extremePoints ℝ) : F x ∈ U := by
    have enough : d ≤ (F x).card := size ▸ many hx
    have exactSize : (F x).card = d := by
      by_contra h
      obtain ⟨T,subT,ct⟩ := exists_subset_card_eq (show d+1 ≤ (F x).card by omega)
      have z := gp T (subT.trans (sub x)) ct (liftAt j w x) (fun i hi => zero x i (subT hi))
      have bad := elev_lift w x
      simp [z,elev] at bad
    refine (spec _).mpr ⟨sub x,exactSize,_,elev_lift w x,zero x,?_⟩
    intro i hi miss
    rw [val_lift i (ok i hi)]
    exact sub_pos.mpr (lt_of_le_of_ne (hx.1 i hi) (fun e => miss (mem_filter.mpr ⟨hi,e⟩)))
  have pre (S : ↥U) : ∃ x ∈ X.extremePoints ℝ, F x = S.val := by
    obtain ⟨sS,card,s,es,van,pos⟩ := (spec _).mp S.property
    let x : Rest j → ℝ := fun t => -s t.val
    have out (i) (hi : i ∈ range n) : valD b s i = rhs b j i - eval x (chartRow b j w i) := by
      rw [← val_lift i (ok i hi),show liftAt j w x = s from lift_back es]
    have eq : F x = S.val := by
      ext i
      constructor
      · intro m
        by_contra miss
        exact (pos i (sub x m) miss).ne' (by
          rw [← show liftAt j w x = s from lift_back es]
          exact zero _ _ m)
      intro m
      exact mem_filter.mpr ⟨sS m,(sub_eq_zero.mp ((out _ (sS m)).symm.trans (van i m))).symm⟩
    refine ⟨x,unique_vertex ?_ ?_,eq⟩
    · intro i hi
      apply sub_nonneg.mp
      rw [← out i hi]
      by_cases h : i ∈ S.val
      · exact (van i h).ge
      exact (pos i hi h).le
    intro y _ inc
    exact (equal x y (eq ▸ card) inc).symm
  choose x vertex inverse using pre
  have inj : Function.Injective x := by
    intro S T e
    exact Subtype.ext ((inverse S).symm.trans ((congrArg F e).trans (inverse T)))
  refine ⟨univ.image x,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe],?_⟩
  ext y
  constructor
  · intro m
    obtain ⟨S,_,rfl⟩ := mem_image.mp m
    exact vertex S
  intro hy
  let S : ↥U := ⟨F y,image y hy⟩
  have eq : F (x S) = F y := inverse S
  exact mem_image.mpr
    ⟨S,mem_univ _,equal (x S) y ((congrArg card eq).trans ((spec _).mp S.property).2.1) eq.subset⟩

end Graviterra.Sweep
end
