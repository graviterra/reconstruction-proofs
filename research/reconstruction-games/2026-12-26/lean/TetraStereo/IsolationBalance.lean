module
public import TetraStereo.IsolationDual
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Graviterra.Absorption
variable {d k R H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}



/-- Exact ordinal equilibrium test on the support. Zero is the target gap. -/
def EqTest (g : Gaps d k) (x : Word d) :=
  ∃ (A : Matrix (Idx k) (Idx d) ℝ) (u : Idx k → ℝ),
    (∀ a, 0 < u a) ∧ (∀ i, ∑ a, u a * A a i = 0) ∧
    (∀ a, ∑ i, A a i * x i = 0) ∧
    ∀ i a b, ext g i a < ext g i b →
      a.elim 0 (fun j => A j i) < b.elim 0 (fun j => A j i)

private def adjustSign (s r : ℝ) := if 0 < r then s*r else r
private theorem strict_sign {s : ℝ} (hs : 0 < s) : StrictMono (adjustSign s) := by
  intro a b hab
  unfold adjustSign
  split_ifs
  · exact mul_lt_mul_of_pos_left hab hs
  · linarith
  · exact lt_of_le_of_lt (by linarith : a ≤ 0) (mul_pos hs (by assumption))
  · exact hab

private theorem axis {I : Type} [Fintype I] (u f : I → ℝ)
    (hu : ∀ i, 0 < u i) (hp : ∃ i, 0 < f i) (hn : ∃ i, f i < 0) :
    ∃ s : ℝ, 0 < s ∧ ∑ i, u i * adjustSign s (f i) = 0 ∧
      ∀ z : I → ℝ, (∀ i, z i ∈ Set.Icc 0 1) →
        |(∑ i, z i * u i * f i) - ∑ i, z i * (u i * adjustSign s (f i))| ≤
        |∑ i, u i * f i| := by
  let a i := max (f i) 0
  let b i := max (-f i) 0
  let A := ∑ i, u i * a i
  let B := ∑ i, u i * b i
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have ha : 0 < A := sum_pos' (fun l _ => mul_nonneg (hu l).le (le_max_right _ _))
    ⟨i,mem_univ _,mul_pos (hu i) (hi.trans_le (le_max_left _ _))⟩
  have hb : 0 < B := sum_pos' (fun l _ => mul_nonneg (hu l).le (le_max_right _ _))
    ⟨j,mem_univ _,mul_pos (hu j) ((neg_pos.mpr hj).trans_le (le_max_left _ _))⟩
  let s := B/A
  have e : s*A = B := div_mul_cancel₀ _ ha.ne'
  have eq (l) : adjustSign s (f l) = s*a l-b l := by
    unfold adjustSign a b
    split
    · rw [max_eq_left (by linarith),max_eq_right (by linarith),sub_zero]
    · rw [max_eq_right (by linarith),max_eq_left (by linarith),mul_zero,zero_sub,neg_neg]
  have diff (l) : u l*f l-u l*adjustSign s (f l) = (1-s)*(u l*a l) := by
    have : f l = a l - b l := by unfold a b;grind
    rw [eq l]
    linear_combination u l * this
  refine ⟨s,div_pos hb ha,?_,?_⟩
  · simp only [eq,mul_sub,sum_sub_distrib,mul_left_comm (u _) s,← mul_sum]
    exact sub_eq_zero.mpr e
  intro z hz
  have tot : ∑ i, u i*f i = (1-s)*A := by
    have ef (i) : f i = a i - b i := by unfold a b;grind
    simp only [ef,mul_sub,sum_sub_distrib]
    change A - B = _
    rw [sub_mul,one_mul,e]
  have v (l) : z l*u l*f l-z l*(u l*adjustSign s (f l)) =
      (1-s)*(z l*(u l*a l)) := by
    rw [mul_assoc,← mul_sub,diff,mul_left_comm]
  rw [tot,← sum_sub_distrib]
  simp only [v,← mul_sum,abs_mul]
  have nn (i) : 0 ≤ u i*a i := mul_nonneg (hu i).le (le_max_right _ _)
  rw [abs_of_nonneg (sum_nonneg (s:=univ) (fun j _ => mul_nonneg (hz j).1 (nn j))),
    abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
    mul_le_of_le_one_left (nn i) (hz i).2) (abs_nonneg _)

def value (g : Gaps d k) (u : Idx k → ℝ) (i : Idx d) :=
  ∑ a, u a * g a i

theorem balance_failure (h : isolates g x B) (hd : 0 < d) (hb : size x+1 ≤ B)
    (no : ¬EqTest g x) (u : Mix (Idx k)) (pos : ∀ a, 0 < u.p a) :
    ∃ (v : Idx k → ℝ) (a b : Idx k),
      (∀ i, 0 ≤ v i ∧ v i ≤ u.p i) ∧ v a = 0 ∧ v b = u.p b ∧
      ∀ i, value g v i ≤ |value g u.p i| := by
  have hp (i) : ∃ a, 0 < (g a i:ℝ) := by exact_mod_cast (h.signs hd hb i).2
  have hn (i) : ∃ a, (g a i:ℝ) < 0 := by exact_mod_cast (h.signs hd hb i).1
  choose s hs zero err using (fun i => axis u.p (fun a => (g a i:ℝ)) pos (hp i) (hn i))
  let A := Matrix.of (fun a i => u.p a * adjustSign (s i) (g a i))
  have bad : ¬Interior A := by
    rintro ⟨w,hw,eq⟩
    apply no
    let F := Matrix.of (fun a i => adjustSign (s i) (g a i) * (w i/(x i:ℝ)))
    have px (i) : 0 < (x i:ℝ) := by exact_mod_cast h.pos i
    refine ⟨F,u.p,pos,?_,?_,?_⟩
    · intro i
      simp only [F,of_apply,← mul_assoc,← sum_mul,zero,zero_mul]
    · intro a
      have e : ∑ i, (u.p a * adjustSign (s i) (g a i))*w i = 0 := congrFun eq a
      rw [show (∑ i, (u.p a * adjustSign (s i) (g a i))*w i) =
        u.p a * ∑ i, adjustSign (s i) (g a i)*w i by simp only [mul_sum,mul_assoc]] at e
      simp only [F,of_apply,mul_assoc,div_mul_cancel₀ _ (px _).ne']
      exact (mul_eq_zero.mp e).resolve_left (pos a).ne'
    · intro i a b hab
      have e (c) : Option.elim c 0 (fun j => F j i) =
          adjustSign (s i) (ext g i c) * (w i/(x i:ℝ)) := by
        cases c
        · simp [ext,adjustSign]
        · rfl
      rw [e,e]
      exact mul_lt_mul_of_pos_right (strict_sign (hs i) (by exact_mod_cast hab))
        (div_pos (hw _) (px _))
  obtain ⟨z,a,b,za,zb,hz,small⟩ := normalized_separator A bad zero
  refine ⟨fun j => z j * u.p j,a,b,fun i =>
    ⟨mul_nonneg (hz i).1 (u.nonneg i),mul_le_of_le_one_left (u.nonneg i) (hz i).2⟩,
    by simp [za],by simp [zb],?_⟩
  intro i
  have e := (abs_le.mp (err i z hz)).2
  have t : (∑ j, z j * (u.p j * adjustSign (s i) (g j i))) ≤ 0 := small i
  unfold value
  linarith

end Graviterra.Isolation
