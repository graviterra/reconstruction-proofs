module
public import TetraStereo.Gaussian.AbstractLaw

/-!
# Graviterra · Trajectory relations in arbitrary complete ranked systems

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Only consecutive arities are needed. The distinguished subspaces are
represented by their represented sets and order. The observation diagram
is closed under projections and simultaneous inverse images. The two rank
requirements are rank-nullity for the first projection and preservation
of rank for an injective final projection. No law or optimization
identities are assumed.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General

open Set Function MeasureTheory

abbrev Word (W : Type) (n : ℕ) := Fin (n+2) → W

def first {W : Type} {n : ℕ} (v : Word W (n+1)) : Word W n := v ∘ Fin.castSucc
def rest {W : Type} {n : ℕ} (v : Word W (n+1)) : Word W n := v ∘ Fin.succ
def path {W : Type} (X : W → W) (n : ℕ) (x : W) : Word W n := fun i => X^[i.val] x
def terminal {W : Type} [Zero W] (n : ℕ) : Set (Word W n) :=
  {v | ∀ i : Fin (n+1), v i.castSucc = 0}

structure Columns (W : Type) [Zero W] (X : W → W) where
  L : ℕ → Layer
  view : ∀ n, (L n).A ↪o Set (Word W n)
  meet : ∀ n p q, view n (p ⊓ q) = view n p ∩ view n q
  traj : ∀ n, view n (L n).T = Set.range (path X n)
  kernel : ∀ n, view n (L n).K = terminal n
  keep : ∀ n p v, v ∈ view n ((L n).e p) → X ∘ v ∈ view n ((L n).e p)
  project : ∀ n p, ∃ q,
    view n ((L n).e q) = first '' view (n+1) ((L (n+1)).e p)
  glue : ∀ n p, ∃ q, view (n+1) ((L (n+1)).e q) =
    {v | first v ∈ view n ((L n).e p) ∧ rest v ∈ view n ((L n).e p)}
  nullity : ∀ n a, ∃ b, view n b = first '' view (n+1) a ∧
    (L (n+1)).r a = (L n).r b + (L (n+1)).r (a ⊓ (L (n+1)).K)
  injective : ∀ n a, Set.InjOn rest (view (n+1) a) →
    ∃ b, view n b = rest '' view (n+1) a ∧ (L (n+1)).r a = (L n).r b

namespace Columns
variable {W : Type} [Zero W] {X : W → W} (C : Columns W X)

lemma rank_le {n : ℕ} {a b : (C.L n).A} (h : C.view n a ⊆ C.view n b) :
    (C.L n).r a ≤ (C.L n).r b := (C.L n).strict.monotone ((C.view n).le_iff_le.mp h)

lemma mass_project (n : ℕ) (p : (C.L (n+1)).X) :
    ∃ a, C.view n a = first '' C.view (n+1) ((C.L (n+1)).e p) ∧
      (C.L n).r a = (C.L (n+1)).mass p - (C.L (n+1)).last p := by
  obtain ⟨a,e,h⟩ := C.nullity n ((C.L (n+1)).e p)
  exact ⟨a,e,eq_sub_iff_add_eq.mpr h.symm⟩

lemma hits_project (n : ℕ) (p : (C.L (n+1)).X) :
    ∃ a, C.view n a = first '' (C.view (n+1) ((C.L (n+1)).e p) ∩ range (path X (n+1))) ∧
      (C.L (n+1)).hits p = (C.L n).r a := by
  let L := C.L (n+1)
  obtain ⟨a,e,h⟩ := C.nullity n (L.e p ⊓ L.T)
  rw [C.meet,C.traj] at e
  have bound : (L.e p ⊓ L.T) ⊓ L.K = ⊥ := by
    rw [inf_assoc,L.disjoint,inf_bot_eq]
  change L.r (L.e p ⊓ L.T) = _ + L.r ((L.e p ⊓ L.T) ⊓ L.K) at h
  rw [bound,L.base,add_zero] at h
  exact ⟨a,e,h⟩

theorem trim (n : ℕ) (p : (C.L (n+1)).X) :
    ∃ q : (C.L n).X,
      (C.L n).mass q ≤ (C.L (n+1)).mass p - (C.L (n+1)).last p ∧
      (C.L (n+1)).hits p ≤ (C.L n).hits q := by
  obtain ⟨q,hq⟩ := C.project n p
  obtain ⟨a,ha,ra⟩ := C.mass_project n p
  obtain ⟨b,hb,rb⟩ := C.hits_project n p
  refine ⟨q,?_,?_⟩
  · rw [← ra]
    exact C.rank_le (hq.trans ha.symm).subset
  rw [rb]
  apply C.rank_le
  rw [hb,C.meet,C.traj,hq]
  rintro _ ⟨v,⟨hv,⟨x,rfl⟩⟩,rfl⟩
  exact ⟨⟨_,hv,rfl⟩,x,rfl⟩

lemma rest_injective {n : ℕ} {S : Set (Word W (n+1))}
    (h : S ⊆ terminal (n+1)) : InjOn rest S := by
  intro v hv w hw e
  funext i
  refine Fin.cases ?_ (fun j => congrFun e j) i
  exact (h hv 0).trans (h hw 0).symm

lemma rest_zero {n : ℕ} {v : Word W (n+1)} (h : v ∈ terminal (n+1)) :
    rest v ∈ terminal n :=
  fun i => h i.succ

theorem extend (n : ℕ) (p : (C.L n).X) :
    ∃ q : (C.L (n+1)).X,
      (C.L (n+1)).mass q - (C.L (n+1)).last q ≤ (C.L n).mass p ∧
      (C.L (n+1)).last q ≤ (C.L n).last p ∧
      (C.L n).hits p ≤ (C.L (n+1)).hits q := by
  obtain ⟨q,hq⟩ := C.glue n p
  refine ⟨q,?_,?_,?_⟩
  · obtain ⟨a,ha,ra⟩ := C.mass_project n q
    rw [← ra]
    apply C.rank_le
    rw [ha,hq]
    rintro _ ⟨v,hv,rfl⟩
    exact hv.1
  · have zero : C.view (n+1) ((C.L (n+1)).e q ⊓ (C.L (n+1)).K) ⊆ terminal (n+1) := by
      rw [C.meet,C.kernel]
      exact inter_subset_right
    obtain ⟨b,hb,rb⟩ := C.injective n _ (rest_injective zero)
    refine rb.trans_le (C.rank_le ?_)
    rw [hb,C.meet,C.meet,C.kernel,C.kernel,hq]
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨hv.1.2,rest_zero hv.2⟩
  · obtain ⟨a,ha,ra⟩ := C.hits_project n q
    rw [ra]
    apply C.rank_le
    rw [ha,C.meet,C.traj,hq]
    rintro _ ⟨hv,⟨x,rfl⟩⟩
    have eq : rest (path X (n+1) x) = X ∘ path X n x := by
      funext i
      exact Function.iterate_succ_apply' X i.val x
    refine ⟨path X (n+1) x,⟨⟨hv,?_⟩,x,rfl⟩,rfl⟩
    rw [eq]
    exact C.keep n p _ hv

def ladder : Ladder := ⟨C.L,C.trim,C.extend⟩

theorem fractional_law :
    ∃! μ : Measure ℝ, μ (Iio 1) = 0 ∧ μ univ ≤ 1 ∧
      (∀ x, C.ladder.curve x = ∫ t, max (x-t) 0 ∂μ) ∧
      ∀ (n : ℕ) (x : ℝ), (n:ℝ)+1 ≤ x → x ≤ (n:ℝ)+2 →
        ∃ p : (C.L n).X, (C.L n).gain n x p = ∫ t, max (x-t) 0 ∂μ ∧
          (∀ q, (C.L n).gain n x q ≤ (C.L n).gain n x p) ∧
          ∀ q, (C.L n).gain n x p ≤ (C.L n).gain n x q → q ≤ p :=
  C.ladder.degree_law

#print axioms fractional_law

end Columns
end Graviterra.General
end
