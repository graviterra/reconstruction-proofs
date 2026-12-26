module
public import TetraStereo.FramingPrefix
/-! # Graviterra · Coupling balanced prefix masses

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Prefixes
variable {d k l : ℕ}

variable {α : Type*} [Fintype α] {p : α → ℤ} {μ f : α → ℝ}

def rank {α : Type*} (r : α → ℤ) (s : α → ℝ) :=
  ∀ a b : Option α, a.elim 0 r < b.elim 0 r → a.elim 0 s < b.elim 0 s

omit [Fintype α] in
theorem opposite (h : rank p f) : rank (-p) (-f) := by
  rintro (_|i) (_|j) e
  · exact (lt_irrefl _ e).elim
  · exact neg_pos.mpr (h (some j) none (neg_pos.mp e))
  · exact neg_neg_of_pos (show 0 < f i from h none (some i) (neg_neg_iff_pos.mp e))
  · exact neg_lt_neg (h (some j) (some i) (neg_lt_neg_iff.mp e))

omit [Fintype α] in
theorem positive (h : rank p f) (hn : ∀ a, p a ≠ 0) (a) : 0 < p a ↔ 0 < f a := by
  refine ⟨h none (some a),fun e => ?_⟩
  rcases (hn a).lt_or_gt with h'|h'
  · exact ((show f a < 0 from h (some a) none h').not_ge e.le).elim
  · exact h'

theorem nonempty [Nonempty α] (h : rank p f) (hn : ∀ a, p a ≠ 0)
    (hu : ∀ a, 0 < μ a) (hz : ∑ a, μ a*f a = 0) : (side p).Nonempty := by
  by_contra he
  have ht (i) : p i < 0 := lt_of_le_of_ne
    (not_lt.mp fun e => he ⟨i,(onside _).mpr e⟩) (hn i)
  exact (sum_neg (s:=univ) (fun i _ => mul_neg_of_pos_of_neg (hu i)
    (show f i < 0 from h (some i) none (ht i))) univ_nonempty).ne hz

def vector (μ : α → ℝ) (p : α → ℤ) (i j a : α) :=
  cut μ p i a - cut μ (-p) j a

def combine (μ : α → ℝ) (p : α → ℤ) (c : α → α → ℝ) (a : α) :=
  ∑ i ∈ side p, ∑ j ∈ side (-p), c i j * vector μ p i j a

theorem total (hu : ∀ a, 0 < μ a) (p : α → ℤ) (c : α → ℝ) :
    (∑ a, μ a * (∑ i ∈ side p, c i * cut μ p i a)) = ∑ i ∈ side p, c i := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = c i * ∑ a, μ a * cut μ p i a := by
      rw [mul_sum]; apply sum_congr rfl;intros;ring
    _ = _ := by rw [cut_mass hu,mul_one]

theorem couple [Nonempty α] (h : rank p f) (hn : ∀ a, p a ≠ 0) (hi : Function.Injective p)
    (hu : ∀ a, 0 < μ a) (hz : ∑ a, μ a*f a = 0) :
    (side p).Nonempty ∧ (side (-p)).Nonempty ∧
    ∃ c : α → α → ℝ, (∀ i ∈ side p, ∀ j ∈ side (-p), 0 < c i j) ∧ combine μ p c = f := by
  have hn' : ∀ a, (-p) a ≠ 0 := fun i => neg_ne_zero.mpr (hn i)
  have hi' : Function.Injective (-p) := fun i j e => hi (neg_inj.mp e)
  have hz' : ∑ a, μ a*(-f) a = 0 := by simp [sum_neg_distrib,hz]
  have hne := nonempty h hn hu hz
  have hne' := nonempty (opposite h) hn' hu hz'
  obtain ⟨c,hc,he⟩ := decompose (f:=f) hu hi (fun a b => h (some a) (some b)) (positive h hn)
  obtain ⟨d,hd,he'⟩ := decompose (f:=-f) hu hi' (fun a b => opposite h (some a) (some b))
    (positive (opposite h) hn')
  let T := ∑ i ∈ side p, c i
  have ht : 0 < T := sum_pos hc hne
  have heq : T = ∑ j ∈ side (-p), d j := by
    unfold T
    rw [←total hu,←total hu (-p),←sub_eq_zero,←sum_sub_distrib]
    apply Eq.trans _ hz
    apply sum_congr rfl
    intro a _
    rw [he,he',←mul_sub,Pi.neg_apply]
    congr 1
    grind
  refine ⟨hne,hne',fun i j => c i*d j/T,
    fun i hi j hj => div_pos (mul_pos (hc i hi) (hd j hj)) ht,funext fun a => ?_⟩
  unfold combine vector
  simp only [mul_sub,sum_sub_distrib]
  have h1 (i) :
      (∑ j ∈ side (-p), c i*d j/T * cut μ p i a) = c i * cut μ p i a := by
    rw [←sum_mul,←sum_div,←mul_sum,←heq,mul_div_cancel_right₀ _ ht.ne']
  rw [sum_congr (g:=fun i => c i * cut μ p i a) rfl (fun i _ => h1 i),he,
    sum_comm (s:=side p)]
  have h2 (j) :
      (∑ i ∈ side p, c i*d j/T * cut μ (-p) j a) = d j * cut μ (-p) j a := by
    rw [←sum_mul,←sum_div,←sum_mul,mul_comm (∑ i ∈ side p, c i),mul_div_cancel_right₀ _ ht.ne']
  rw [sum_congr (g:=fun j => d j * cut μ (-p) j a) rfl (fun j _ => h2 j),he',Pi.neg_apply]
  grind

end Graviterra.Isolation.Prefixes
