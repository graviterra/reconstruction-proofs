module
public import TetraStereo.Gaussian.AbstractTools
public import Mathlib.Tactic.Ring

/-!
# Graviterra · Fractional prediction on a complete rank lattice

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A layer is a complete lattice of observations inside a ranked lattice.
Only the observation lattice must be complete. At one trajectory length,
T denotes the trajectory relation and K the kernel of deleting the last
entry. The two meet only at zero. Normalization here is per input lane.
-/

@[expose] public section

noncomputable section
namespace Graviterra.General

open Primary.Minimum Filter Topology

structure Layer where
  A : Type
  [lattice : Lattice A]
  [zero : OrderBot A]
  X : Type
  [complete : CompleteLattice X]
  e : X ↪o A
  zero_eq : e ⊥ = ⊥
  cap : ∀ p q, e (p ⊓ q) = e p ⊓ e q
  join : ∀ p q, e (p ⊔ q) = e p ⊔ e q
  r : A → ℝ
  strict : StrictMono r
  base : r ⊥ = 0
  valuation : ∀ a b, r (a ⊔ b) + r (a ⊓ b) = r a + r b
  chain : ContinuousOrder (fun p => r (e p))
  T : A
  K : A
  bound : r T ≤ 1
  disjoint : T ⊓ K = ⊥

attribute [instance] Layer.lattice Layer.zero Layer.complete

namespace Layer

variable (L : Layer)
def mass (p : L.X) := L.r (L.e p)
def contact (a : L.A) (p : L.X) := L.r (L.e p ⊓ a)
def hits (p : L.X) := L.contact L.T p
def last (p : L.X) := L.contact L.K p

lemma nonneg (a : L.A) : 0 ≤ L.r a :=
  L.base ▸ L.strict.monotone (bot_le (a := a))

lemma hit_le (p : L.X) : L.hits p ≤ 1 :=
  (L.strict.monotone inf_le_right).trans L.bound

lemma budget (p : L.X) : L.hits p + L.last p ≤ L.mass p := by
  have zero : (L.e p ⊓ L.T) ⊓ (L.e p ⊓ L.K) = ⊥ := by
    apply le_bot_iff.mp
    rw [← L.disjoint]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)
  have h := L.valuation (L.e p ⊓ L.T) (L.e p ⊓ L.K)
  rw [zero,L.base,add_zero] at h
  exact h.symm.trans_le (L.strict.monotone (sup_le inf_le_left inf_le_left))

lemma super (a : L.A) (p q : L.X) :
    L.contact a p + L.contact a q ≤ L.contact a (p ⊔ q) + L.contact a (p ⊓ q) := by
  unfold contact
  rw [L.cap,L.join,← L.valuation]
  have e : L.e p ⊓ a ⊓ (L.e q ⊓ a) = L.e p ⊓ L.e q ⊓ a := by
    rw [inf_inf_inf_comm,inf_idem]
  rw [e]
  exact add_le_add (L.strict.monotone (sup_le
    (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))) le_rfl

lemma contract (a : L.A) {p q : L.X} (h : p ≤ q) :
    L.contact a p ≤ L.contact a q ∧ L.contact a q - L.contact a p ≤ L.mass q - L.mass p := by
  have t := L.e.monotone h
  refine ⟨L.strict.monotone (inf_le_inf_right _ t),?_⟩
  have v := L.strict.monotone (sup_le_sup t (le_refl a))
  unfold contact mass
  linarith only [L.valuation (L.e p) a,L.valuation (L.e q) a,v]

lemma continuity (a : L.A) : ContinuousOrder (L.contact a) := by
  constructor
  · intro u hu
    have h (n : ℕ) := L.contract a (le_iSup u n)
    have lim := (L.chain.up u hu).sub_const (L.mass (⨆ n, u n))
    have v := lim.add_const (L.contact a (⨆ n, u n))
    change Tendsto _ _ (𝓝 (L.mass _ - L.mass _ + _)) at v
    rw [sub_self,zero_add] at v
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le v tendsto_const_nhds
      (fun n => by change L.mass _ - L.mass _ + _ ≤ _; linarith only [(h n).2])
      (fun n => (h n).1)
  intro u hu
  have h (n : ℕ) := L.contract a (iInf_le u n)
  have lim := (L.chain.down u hu).sub_const (L.mass (⨅ n, u n))
  have v := lim.add_const (L.contact a (⨅ n, u n))
  change Tendsto _ _ (𝓝 (L.mass _ - L.mass _ + _)) at v
  rw [sub_self,zero_add] at v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun n => (h n).1)
    (fun n => by change _ ≤ L.mass _ - L.mass _ + _; linarith only [(h n).2])

/-- The rank-nullity form of the fractional trajectory gain. -/
def gain (n : ℕ) (q : ℝ) (p : L.X) :=
  q * L.hits p + ((n : ℝ) + 2 - q) * L.last p - L.mass p

lemma bottom (n : ℕ) (q : ℝ) : L.gain n q ⊥ = 0 := by
  simp [gain,hits,last,mass,contact,L.zero_eq,L.base]

lemma slope (n : ℕ) (p : L.X) {a b : ℝ} (h : a ≤ b) :
    L.gain n b p - L.gain n a p ≤ b - a := by
  unfold gain
  have h₀ : 0 ≤ L.last p := L.nonneg _
  nlinarith only [mul_le_mul_of_nonneg_left (L.hit_le p) (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr h) h₀]

theorem greatest_gain (n : ℕ) {q : ℝ} (h : 0 ≤ q) (h' : q ≤ (n:ℝ)+2) :
    ∃ p : L.X, (∀ s, L.gain n q s ≤ L.gain n q p) ∧
      ∀ s, L.gain n q p ≤ L.gain n q s → s ≤ p := by
  let b := (n:ℝ)+2-q
  have hb : 0 ≤ b := sub_nonneg.mpr h'
  let loss := fun p => L.mass p - (q * L.hits p + b * L.last p)
  have lower : BddBelow (Set.range loss) := by
    refine ⟨0 - (q * 1 + b * L.r L.K),?_⟩
    rintro _ ⟨p,rfl⟩
    exact sub_le_sub (L.nonneg _) (add_le_add
      (mul_le_mul_of_nonneg_left (L.hit_le _) h)
      (mul_le_mul_of_nonneg_left (L.strict.monotone inf_le_right) hb))
  have cont : ContinuousOrder loss := by
    constructor
    · intro u hu
      exact (L.chain.up u hu).sub (((L.continuity L.T).up u hu).const_mul q |>.add
        (((L.continuity L.K).up u hu).const_mul b))
    intro u hu
    exact (L.chain.down u hu).sub (((L.continuity L.T).down u hu).const_mul q |>.add
      (((L.continuity L.K).down u hu).const_mul b))
  have sub (p s : L.X) : loss (p ⊔ s) + loss (p ⊓ s) ≤ loss p + loss s := by
    have e : L.mass (p ⊔ s) + L.mass (p ⊓ s) = L.mass p + L.mass s := by
      unfold mass
      rw [L.join,L.cap,L.valuation]
    unfold loss hits last
    linarith only [e,mul_le_mul_of_nonneg_left (L.super L.T p s) h,
      mul_le_mul_of_nonneg_left (L.super L.K p s) hb]
  obtain ⟨p,hp,hmax⟩ := greatest loss L.mass (L.strict.comp L.e.strictMono) lower cont sub
  have eq (x : L.X) : loss x = -L.gain n q x := by unfold loss gain b; ring
  simp only [eq,neg_le_neg_iff] at hp hmax
  exact ⟨p,hp,hmax⟩

#print axioms greatest_gain

end Layer
end Graviterra.General
end
