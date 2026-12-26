module
public import TetraStereo.ClosurePrice

@[expose] public section
/-!
# Graviterra • One ambient experiment for many joint spectra

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Realizations of the pulled-back closure necessarily tie any two labels
with equal image. Consequently one can use a single rival set throughout.
-/

noncomputable section
namespace Graviterra.Cycles
open Graviterra.Capped Graviterra.History Finset
open scoped Classical
variable {V W D P J Q : Type} {K : Set (Set P)}

def pull (π : W → V) (C : Set V → Set V) (X : Set W) := π ⁻¹' C (π '' X)

theorem pull_closed {C : Set V → Set V} {π : W → V} (cl : Closed C) : Closed (pull π C) where
  empty := by simp [pull,cl.empty]
  ext X a h := cl.ext _ (Set.mem_image_of_mem π h)
  mono h _ hx := cl.mono (Set.image_mono h) hx
  idem X := by
    ext a
    change π a ∈ C (π '' (π ⁻¹' C (π '' X))) ↔ π a ∈ C (π '' X)
    constructor
    · intro h
      have big := cl.mono (Set.image_preimage_subset π (C (π '' X))) h
      rwa [cl.idem] at big
    · exact fun h => cl.ext _ (Set.mem_image_of_mem π h)

theorem pull_model {C : Set V → Set V} {π : W → V} {s : V → D → ℝ}
    (model : Models C s) : Models (pull π C) (s ∘ π) := by
  intro X a
  change π a ∈ C (π '' X) ↔ _
  rw [model]
  constructor
  · intro h d
    obtain ⟨_,⟨u,hu,rfl⟩,le⟩ := h d
    exact ⟨u,hu,le⟩
  · intro h d
    obtain ⟨u,hu,le⟩ := h d
    exact ⟨π u,Set.mem_image_of_mem π hu,le⟩

theorem descend {C : Set V → Set V} {π : W → V} {s : W → D → ℝ} (cl : Closed C)
    (sur : Function.Surjective π) (model : Models (pull π C) s) :
    ∃ u : V → D → ℝ, Models C u ∧ s = u ∘ π := by
  choose f hf using sur
  have le {a b : W} (eq : π a = π b) (d : D) : s a d ≤ s b d := by
    have h : a ∈ pull π C {b} := cl.ext _ ⟨b,rfl,eq.symm⟩
    obtain ⟨x,hx,l⟩ := (model _ _).mp h d
    rwa [Set.mem_singleton_iff.mp hx] at l
  refine ⟨s ∘ f,?_,?_⟩
  · intro X i
    have pull_iff : f i ∈ pull π C (f '' X) ↔ i ∈ C X := by
      simp [pull,hf,Set.image_image]
    rw [← pull_iff,model]
    constructor
    · intro h d
      obtain ⟨_,⟨a,ha,rfl⟩,l⟩ := h d
      exact ⟨a,ha,l⟩
    · intro h d
      obtain ⟨a,ha,l⟩ := h d
      exact ⟨f a,Set.mem_image_of_mem f ha,l⟩
  · funext a d
    exact le_antisymm (le (hf (π a)).symm d) (le (hf (π a)) d)

theorem pull_win [Fintype D] (π : W → V) (s : V → D → ℝ) (i : W) (A : Set W) (n : ℕ) :
    Win (s ∘ π) i A n ↔ Win s (π i) (π '' A) n := by
  constructor
  · rintro ⟨x,cost,h⟩
    refine ⟨x,cost,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact h a ha
  · rintro ⟨x,cost,h⟩
    exact ⟨x,cost,fun a ha => h _ (Set.mem_image_of_mem π ha)⟩

def Spectrum (C : Set V → Set V) (point : P → V) (A : Set V) (t : P → ℕ) :=
  ∃ (D : Type) (_ : Fintype D) (s : V → D → ℝ), Models C s ∧
    ∀ i n, Win s (point i) A n ↔ t i + 2 ≤ n

theorem pull_spectrum {C : Set V → Set V} (cl : Closed C) {π : W → V}
    (sur : Function.Surjective π) (p : P → W) (A : Set W) (t : P → ℕ) :
    Spectrum (pull π C) p A t ↔ Spectrum C (π ∘ p) (π '' A) t := by
  constructor
  · rintro ⟨D,_,s,model,first⟩
    obtain ⟨u,h,rfl⟩ := descend cl sur model
    exact ⟨D,inferInstance,u,h,fun i n => (pull_win π u (p i) A n).symm.trans (first _ _)⟩
  · rintro ⟨D,_,s,model,first⟩
    exact ⟨D,inferInstance,s ∘ π,pull_model model,fun i n =>
      (pull_win π s (p i) A n).trans (first _ _)⟩


abbrev AllRivals (F : J → Set (Set P)) := ∀ j, Rival (F j)

def π (F : J → Set (Set P)) (j : J) : P ⊕ AllRivals F → Label (F j) :=
  Sum.map id (fun a => a j)

theorem fill (F : J → Set (Set P)) (j : J) (a : Rival (F j)) :
    ∃ t : AllRivals F, t j = a :=
  ⟨Function.update (fun k => (⟨∅,by simp [atMost]⟩ : Rival (F k))) j a,by simp⟩

theorem onto (F : J → Set (Set P)) (j : J) : Function.Surjective (π F j) := by
  rintro (i|a)
  · exact ⟨.inl i,rfl⟩
  · obtain ⟨t,rfl⟩ := fill F j a
    exact ⟨.inr t,rfl⟩

theorem rival_image (F : J → Set (Set P)) (j : J) :
    π F j '' (Set.range Sum.inr : Set (P ⊕ AllRivals F)) = rivals (F j) := by
  ext x
  constructor
  · rintro ⟨_,⟨t,rfl⟩,rfl⟩
    exact ⟨t j,rfl⟩
  · rintro ⟨a,rfl⟩
    obtain ⟨t,rfl⟩ := fill F j a
    exact ⟨_,⟨t,rfl⟩,rfl⟩

variable [Fintype P] [Nonempty P] [Fintype J] [Fintype Q]

def Programmable (b : J → Q → ℕ) (F : J → Set (Set P)) : Prop :=
  ∃ (B W G : Type) (_ : Finite B) (_ : Finite W) (_ : Finite G)
    (v : P ⊕ B → W) (g : G → W) (M : Q → Set W → Set W),
    Function.Injective (Sum.elim v g) ∧ (∀ q, Coatomistic (M q)) ∧
      ∀ j, let read := fun X => v ⁻¹' Mixed M (b j) (Labels v g X)
           Closed read ∧
           ∀ t, Spectrum read Sum.inl (Set.range Sum.inr) t ↔ allowed (F j) t

/-- CONTRACTIONS §3. Supports every joint spectrum on one common set of
questions. Each spectrum refers to fresh realizations after contraction. -/
theorem common (b : J → Q → ℕ) (F : J → Set (Set P))
    (pos : ∀ j, ∃ q, 0 < b j q) (anti : ∀ j k, b j ≤ b k → j = k)
    (cx : ∀ j, Complex (F j)) : Programmable b F := by
  let T (j : J) := pull (π F j) (C (F j))
  have tc (j : J) : Closed (T j) := pull_closed closed
  obtain ⟨W,G,fw,fg,v,g,M,inj,coat,obs⟩ := MixedProgram.universal b T pos anti tc
  refine ⟨AllRivals F,W,G,inferInstance,fw,fg,v,g,M,inj,coat,?_⟩
  intro j
  have eq : (fun X => v ⁻¹' Mixed M (b j) (Labels v g X)) = T j := funext (obs j)
  dsimp only
  rw [eq]
  refine ⟨tc j,?_⟩
  intro t
  unfold T
  rw [pull_spectrum closed (onto F j),rival_image]
  exact joint_spectrum (cx j)

def address {n : ℕ} (j : Fin n) (q : Bool) := if q then j.val + 1 else n - j.val

theorem two_types {n : ℕ} (F : Fin n → Set (Set P)) (cx : ∀ j, Complex (F j)) :
    Programmable address F := by
  apply common _ F (fun j => ⟨true,by simp [address]⟩) _ cx
  intro j k h
  have h₁ := h true
  have h₂ := h false
  simp [address] at h₁ h₂
  exact Fin.ext (by omega)

end Graviterra.Cycles
