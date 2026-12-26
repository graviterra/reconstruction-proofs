module
public import TetraStereo.SpectralTwoSpectrum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Graviterra. Integer construction for private rivals.
Strictly negative entries away from a private rival's own column permit a direct
minimum-ratio argument. No perturbation of a nullspace is needed. -/
@[expose] public section
namespace Graviterra.Isolation
open Finset
variable {d k : ℕ} {g : Gaps d k} {x : Word d}

def exclusive (g : Gaps d k) (i : Option (Fin d)) (a : Option (Fin k)) :=
  0 < g a i ∧ ∀ j, j ≠ i → g a j < 0

structure Cover (g : Gaps d k) : Prop where
  nonzero (a i) : g a i ≠ 0
  hit (a) : ∃ i, 0 < g a i
  own (i) : ∃ a, exclusive g i a

structure Balanced (g : Gaps d k) (x : Word d) : Prop where
  pos (i) : 0 < x i
  nn (a) : 0 ≤ score (g a) x
  own (i) : ∃ a, exclusive g i a ∧ score (g a) x = 0

theorem Cover.balanced_ones (hg : Cover g) (hd : 0 < d) :
    ∃ u, respects g u ∧ Balanced u (fun _ => 1) := by
  let C := ∑ a, |size (g a)|
  let M := 2*C+1
  have hc : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  have hm (a) : |size (g a)| ≤ C :=
    single_le_sum (f:=fun a => |size (g a)|) (fun _ _ => abs_nonneg _) (mem_univ _)
  have hp : 0 < M := by unfold M;omega
  have hsel (i) : ∃ a, exclusive g i a ∧
      ∀ b, exclusive g i b → size (g a) ≤ size (g b) := by
    obtain ⟨a,ha⟩ := hg.own i
    classical
    obtain ⟨u,hu,hmin⟩ := exists_min_image (univ.filter (exclusive g i))
      (fun v => size (g v)) ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    exact ⟨u,(mem_filter.mp hu).2,fun b hb => hmin b (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩
  choose p hpriv hmin using hsel
  let W (i) := ((d:ℤ)+1)*M - size (g (p i))
  let u : Gaps d k := fun a i => g a i - M + if 0 < g a i then W i else 0
  have hw (i) : M ≤ W i := by
    unfold W
    have h1 := (abs_le.mp (hm (p i))).2
    have h2 : C < M := by unfold M;omega
    nlinarith [show (1:ℤ) ≤ d by omega]
  have ht (i) (a) : ext u i a = ext g i a +
      (if 0 < ext g i a then W i - M else if ext g i a < 0 then -M else 0) := by
    cases a with
    | none => simp [ext]
    | some a =>
      have := hg.nonzero a i
      simp only [ext,u]
      split_ifs <;> omega
  have ho : respects g u := by
    intro i a b hab
    rw [ht,ht]
    have := hw i
    split_ifs <;> omega
  have he (a) : score (u a) (fun _ => 1) =
      size (g a) - ((d:ℤ)+1)*M + ∑ i, if 0 < g a i then W i else 0 := by
    simp only [score,u,mul_one,size,sum_add_distrib,sum_sub_distrib,sum_const,
      card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hsingle (a i) (h : exclusive g i a) :
      score (u a) (fun _ => 1) = size (g a) - size (g (p i)) := by
    rw [he,sum_eq_single i]
    · rw [ite_eq_left h.1]; unfold W;ring
    · intro j _ hj
      exact ite_eq_right (not_lt.mpr (h.2 _ hj).le)
    · simp
  refine ⟨u,ho,fun _ => by decide,?_,?_⟩
  · intro a
    obtain ⟨i,hi⟩ := hg.hit a
    by_cases h : exclusive g i a
    · rw [hsingle _ _ h];exact sub_nonneg.mpr (hmin i a h)
    obtain ⟨j,hj,hne⟩ : ∃ j, 0 < g a j ∧ j ≠ i := by
      by_contra! hh
      exact h ⟨hi,fun j hj => by
        have := hg.nonzero a j
        by_contra! hge
        exact hj (hh j (by omega))⟩
    have hpair : W i + W j ≤ ∑ b, if 0 < g a b then W b else 0 := by
      have hle := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset _))
        (f:=fun b => if 0 < g a b then W b else 0)
        (fun b _ _ => by split; exact hp.le.trans (hw b); exact le_rfl)
      simpa [hne.symm,hi,hj] using hle
    rw [he]
    have h1 := abs_le.mp (hm a)
    have h2 := abs_le.mp (hm (p i))
    have h3 := abs_le.mp (hm (p j))
    unfold W at hpair
    have h4 : (d:ℤ) ≥ 1 := by omega
    have h5 : 2*C < M := by unfold M;omega
    nlinarith [hpair]
  · intro i
    refine ⟨p i,⟨ho i none (some (p i)) (hpriv i).1,fun j hj =>
      ho j (some (p i)) none ((hpriv i).2 j hj)⟩,?_⟩
    rw [hsingle _ _ (hpriv i),sub_self]


theorem Balanced.units (h : Balanced g (fun _ => 1)) (w : Word d) (hw : ∀ i, 0 ≤ w i) :
    (∀ a, 0 ≤ score (g a) w) ↔ ∀ i, w i = w none := by
  constructor
  · intro hpos
    obtain ⟨i,_,hi⟩ := exists_min_image univ w univ_nonempty
    obtain ⟨a,⟨_,hne⟩,ha⟩ := h.own i
    have hf (j) : g a j*(w j - w i) ≤ 0 := by
      by_cases he : j=i
      · simp [he]
      exact mul_nonpos_of_nonpos_of_nonneg (hne _ he).le (sub_nonneg.mpr (hi _ (mem_univ _)))
    have hz : (∑ j, g a j*(w j-w i)) = 0 := by
      apply le_antisymm (sum_nonpos (fun j _ => hf j))
      simp only [score,mul_one] at ha
      simp only [mul_sub,sum_sub_distrib,←sum_mul,ha,zero_mul,sub_zero]
      exact hpos a
    have eq (j) : w j = w i := by
      by_cases he : j=i
      · rw [he]
      have hu := (sum_eq_zero_iff_of_nonpos fun b _ => hf b).mp hz j (mem_univ _)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left (hne _ he).ne)
    exact fun j => (eq j).trans (eq none).symm
  · intro he a
    have hp := h.nn a
    simp only [score,mul_one] at hp
    rw [show w = fun _ => w none from funext he,score,←sum_mul]
    exact mul_nonneg hp (hw _)

theorem Cover.ray_table (hg : Cover g) (hd : 0 < d) (hx : ∀ i, 0 < x i) :
    ∃ u, respects g u ∧ ∀ (w : Word d), (∀ i, 0 ≤ w i) →
      ((∀ a, 0 ≤ score (u a) w) ↔ ray x w) := by
  let P := ∏ i, x i
  have hp : 0 < P := prod_pos fun i _ => hx i
  have hm (i) : ∃ v : ℤ, x i * v = P := by
    obtain ⟨v,hv⟩ := dvd_prod_of_mem x (mem_univ i)
    exact ⟨v,hv.symm⟩
  choose m hmul using hm
  have hpos (i) : 0 < m i := pos_of_mul_pos_right ((hmul i).symm ▸ hp) (hx i).le
  obtain ⟨u,hu,hbal⟩ := hg.balanced_ones hd
  let f : Gaps d k := fun a i => u a i * m i
  refine ⟨f,hu.trans ?_,fun w hw => ?_⟩
  · intro i a b hab
    have he (a) : ext f i a = ext u i a * m i := by cases a <;> simp [ext,f]
    rw [he,he]
    exact mul_lt_mul_of_pos_right hab (hpos _)
  · let v : Word d := fun i => m i*w i
    have hv (i) : 0 ≤ v i := mul_nonneg (hpos _).le (hw _)
    have he (a) : score (f a) w = score (u a) v := by simp only [score,f,v,mul_assoc]
    have eq (i : Fin d) : v (some i) = v none ↔ w (some i)*x none = w none*x (some i) := by
      have hf (j) : x j * v j = P * w j := by unfold v;rw [←mul_assoc,hmul]
      constructor
      · intro h
        apply mul_left_cancel₀ hp.ne'
        linear_combination (x (some i)*x none)*h + x (some i)*hf none - x none*hf (some i)
      · intro h
        apply mul_left_cancel₀ (mul_pos (hx (some i)) (hx none)).ne'
        linear_combination x none*hf (some i) - x (some i)*hf none + P*h
    simp only [he]
    rw [hbal.units v hv]
    exact ⟨fun h i => (eq i).mp (h _),fun h i => by
      cases i with
      | none => rfl
      | some i => exact (eq i).mpr (h i)⟩

end Graviterra.Isolation
