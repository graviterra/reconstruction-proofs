module
public import TetraStereo.Empty

@[expose] public section
/-!
# Graviterra · Exposing the nonzero contact rays
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ceiling
open Finset
variable {J : Type}
set_option maxHeartbeats 900000

variable [Fintype J]
def nz (J : Type) : Set (Pt J) := {y | y ∈ D J ∧ y ≠ 0}

omit [Fintype J] in
theorem nz_label {y : Pt J} (hy : y ∈ nz J) : ∃ k, y.1 = p k ∧ good k y.2 :=
  Or.resolve_left hy.1 hy.2

theorem bare_ray (fin : (nz J).Finite) {x : Pt J} {i : Label}
    (e : x.1 = p i) (hi : i.val < 30) (z : ∀ j, x.2 j = 0) :
    ∃ g : Form J, ∀ y ∈ nz J, 0 ≤ g y ∧ (g y = 0 ↔ y = x) := by
  have hne : i ≠ 30 := by intro h; subst i; omega
  obtain ⟨g,hg⟩ := glue fin (hd (face i)) (sumτ i)
    (fun y h => lower_face i y h.1)
    (fun y h w => (sum_bits i y (digit_face hne ⟨h.1,w⟩).1).1)
  let f : Form J := dot L (p i) • hd (separate i) - dot (separate i) (p i) • hd L
  have test (y : Pt J) (hy : y ∈ nz J) (gy : g y = 0) :
      0 ≤ f y ∧ (f y = 0 → y = x) := by
    obtain ⟨w,u⟩ := (hg y hy).2.mp gy
    have ty := (sum_bits i y (digit_face hne ⟨hy.1,w⟩).1).2.mp u
    obtain ⟨k,ek,hk⟩ := nz_label hy
    have kle : k.val ≤ 30 := by
      by_contra! kl
      obtain ⟨j,n⟩ := hk.2.2.2 kl
      exact n (ty j)
    rw [hd_app,ek] at w
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hd_app,ek]
    by_cases a : i = k
    · subst k
      rw [mul_comm (dot L (p i)),sub_self]
      exact ⟨le_rfl,fun _ => Prod.ext (ek.trans e.symm) (funext fun j => (ty j).trans (z j).symm)⟩
    have l := mul_pos (unary i).2.2.2.1 (((faces i k hk.1).2 w).2.2.2.1 hi kle a)
    have r := mul_neg_of_neg_of_pos ((unary i).2.2.2.2.1 hi) (unary k).2.2.2.1
    exact ⟨by omega,fun _ => by omega⟩
  obtain ⟨r,hr⟩ := glue fin g f (fun y hy => (hg y hy).1) (fun y hy w => (test y hy w).1)
  refine ⟨r,fun y hy => ⟨(hr y hy).1,?_⟩⟩
  rw [(hr y hy).2]
  constructor
  · rintro ⟨a,b⟩; exact (test y hy a).2 b
  rintro rfl
  refine ⟨(hg _ hy).2.mpr ⟨on_face e,(sum_bits i y (fun j => Or.inl (z j))).2.mpr z⟩,?_⟩
  simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hd_app,e]
  ring

def discrepancy (i : Label) (x : Pt J) (j : J) : Form J :=
  if x.2 j = 0 then dot L (p i) • τ i j else hd L - dot L (p i) • τ i j

theorem pinpoint {i : Label} {x y : Pt J} (e : x.1 = p i) (ex : good i x.2)
    (ek : y.1 = p i) (hy : good i y.2) :
    0 ≤ (∑ j, discrepancy i x j : Form J) y ∧
    ((∑ j, discrepancy i x j : Form J) y = 0 ↔ y = x) := by
  have h (j : J) : 0 ≤ discrepancy i x j y ∧ (discrepancy i x j y = 0 ↔ y.2 j = x.2 j) := by
    have b := bit i (hy.2.1 j)
    have hp := (unary i).2.2.2.1
    unfold discrepancy
    by_cases z : x.2 j = 0
    · rw [ite_eq_left z,LinearMap.smul_apply,smul_eq_mul,τ_app,z]
      exact ⟨mul_nonneg hp.le b.1, by rw [mul_eq_zero,or_iff_right hp.ne',b.2.2.1]⟩
    rw [ite_eq_right z,LinearMap.sub_apply,hd_app,ek,LinearMap.smul_apply,smul_eq_mul,τ_app,
      (ex.2.1 j).resolve_left z]
    have fact (a c : ℤ) : a-a*c = a*(1-c) := by ring
    rw [fact]
    exact ⟨mul_nonneg hp.le (sub_nonneg.mpr b.2.1),by
      rw [mul_eq_zero,or_iff_right hp.ne',sub_eq_zero,eq_comm,b.2.2.2]⟩
  have hn : ∀ j ∈ univ, 0 ≤ discrepancy i x j y := fun j _ => (h j).1
  rw [LinearMap.sum_apply]
  refine ⟨sum_nonneg hn,?_⟩
  rw [sum_eq_zero_iff_of_nonneg hn]
  exact ⟨fun t => Prod.ext (ek.trans e.symm) (funext fun j => (h j).2.mp (t j (mem_univ j))),
    fun eq j _ => (h j).2.mpr (by rw [eq])⟩

theorem corner_ray (fin : (nz J).Finite) {x : Pt J} {i : Label}
    (e : x.1 = p i) (ex : good i x.2) (j : J) (pj : x.2 j ≠ 0) :
    ∃ g : Form J, ∀ y ∈ nz J, 0 ≤ g y ∧ (g y = 0 ↔ y = x) := by
  let a := dot (height i) (p i)
  let f : Form J := hd (height i) - a • τ i j
  have hp : 0 < a := (unary i).2.2.1
  have test (y : Pt J) (hy : y ∈ nz J) (w : hd (face i) y = 0) :
      0 ≤ f y ∧ (f y = 0 → y.1 = p i ∧ good i y.2) := by
    obtain ⟨k,ek,hk⟩ := nz_label hy
    simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    by_cases eq : i = k
    · subst k
      refine ⟨?_,fun _ => ⟨ek,hk⟩⟩
      rw [hd_app,ek,τ_app,sub_nonneg]
      exact mul_le_of_le_one_right hp.le (bit i (hk.2.1 j)).2.1
    have h := (strict_height eq ek hk w j a hp (by unfold a; omega)).2 le_rfl
    exact ⟨by omega,fun _ => by omega⟩
  obtain ⟨g,hg⟩ := glue fin (hd (face i)) f (fun y h => lower_face i y h.1)
    (fun y hy w => (test y hy w).1)
  have h (y : Pt J) (hy : y ∈ nz J) (gy : g y = 0) : y.1 = p i ∧ good i y.2 := by
    obtain ⟨w,r⟩ := (hg y hy).2.mp gy
    exact (test y hy w).2 r
  obtain ⟨r,hr⟩ := glue fin g (∑ l, discrepancy i x l) (fun y hy => (hg y hy).1)
    (fun y hy w => (pinpoint e ex (h y hy w).1 (h y hy w).2).1)
  refine ⟨r,fun y hy => ⟨(hr y hy).1,?_⟩⟩
  rw [(hr y hy).2]
  constructor
  · rintro ⟨w,r'⟩
    exact (pinpoint e ex (h y hy w).1 (h y hy w).2).2.mp r'
  rintro rfl
  refine ⟨(hg _ hy).2.mpr ⟨on_face e,?_⟩,(pinpoint e ex e ex).2.mpr rfl⟩
  have u : τ i j y = 1 := (bit i (ex.2.1 j)).2.2.2.mpr ((ex.2.1 j).resolve_left pj)
  simp only [f,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hd_app,e,u,mul_one,a,sub_self]

theorem exposed_rays (fin : (D J).Finite) (c : Contact J) :
    ∃ f : Form J, f c.val = 0 ∧ ∀ z ∈ D J, z ≠ 0 → z ≠ c.val → 0 < f z := by
  have hz : c.val ∈ nz J := ⟨c.property.1,c.property.2.1⟩
  obtain ⟨i,e,ex⟩ := nz_label hz
  have nf : (nz J).Finite := fin.subset fun _ h => h.1
  have ax : ∃ g : Form J, ∀ y ∈ nz J, 0 ≤ g y ∧ (g y = 0 ↔ y = c.val) := by
    by_cases h : ∃ j, c.val.2 j ≠ 0
    · obtain ⟨j,hj⟩ := h; exact corner_ray nf e ex j hj
    push Not at h
    have hi : i.val < 30 := by
      by_contra! ge
      by_cases eq : i = 30
      · subst i; exact c.property.2.2 (Prod.ext e (funext h))
      obtain ⟨j,hj⟩ := ex.2.2.2 (by omega)
      exact hj (h j)
    exact bare_ray nf e hi h
  obtain ⟨f,hf⟩ := ax
  refine ⟨f,(hf _ hz).2.mpr rfl,?_⟩
  intro z hd ne nx
  obtain ⟨a,b⟩ := hf z ⟨hd,ne⟩
  exact lt_of_le_of_ne a (Ne.symm (mt b.mp nx))

#print axioms exposed_rays

end Graviterra.Ceiling
