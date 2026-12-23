module
public import TetraStereo.Spectrum
public import TetraStereo.Needed
public import TetraStereo.Enclose

@[expose] public section
/-!
# Graviterra · Equality and rigidity at the upper panel count
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Filter Finset Graviterra.Capacity Graviterra.Cyclic Graviterra.Facets.Polar
open scoped Classical
variable {D : Type} [Fintype D] [Nontrivial D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {V : Finset (D → ℝ)}
set_option maxHeartbeats 1000000

theorem dual_bound (A : Finset (D → ℝ)) (z : D → ℝ)
    (sub : (V : Set _) ⊆ (dual A z).extremePoints ℝ) :
    V.card ≤ F (Fintype.card D) (A.card + Fintype.card D) := by
  obtain ⟨a,G,e⟩ := inequalities A z
  rw [e] at sub
  simpa only [Fintype.card_sum,Fintype.card_coe] using LinearBound.real_bound _ a G V sub

lemma saturate {k : ℕ} (small : A.card ≤ k)
    (size : V.card = F (Fintype.card D) (k+Fintype.card D))
    (sub : (V : Set _) ⊆ (dual A 0).extremePoints ℝ) :
    A.card = k ∧ (dual A 0).extremePoints ℝ ⊆ (V : Set _) := by
  have hd : 2 ≤ Fintype.card D := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial D›
  obtain n|n := small.eq_or_lt
  · refine ⟨n,?_⟩
    intro v hv
    by_contra miss
    have h : ((insert v V : Finset _) : Set _) ⊆ (dual A 0).extremePoints ℝ := by
      rw [coe_insert]
      exact Set.insert_subset hv sub
    have ge := dual_bound _ _ h
    rw [card_insert_of_notMem miss,n] at ge
    omega
  have lo := dual_bound A 0 sub
  have lt := (count_growth hd (show Fintype.card D ≤ A.card + Fintype.card D by omega)).trans
    (count_mono _ (show A.card + Fintype.card D + 1 ≤ k + Fintype.card D by omega))
  omega

theorem mandatory {k : ℕ} (small : A.card ≤ k) (data : covers H Set.univ A)
    (size : V.card = F (Fintype.card D) (k+Fintype.card D))
    (sub : (V : Set _) ⊆ (dual A 0).extremePoints ℝ) :
    A.card = k ∧ ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j := by
  have card := (saturate small size sub).1
  refine ⟨card,?_⟩
  intro a ha
  have strict : ∃ w, strictAt A a w := by
    by_contra! bad
    have reduced : covers H Set.univ (A.erase a) := by
      refine ⟨fun x hx => data.1 x (mem_of_mem_erase hx),?_⟩
      intro w _
      obtain ⟨x,hx,eq⟩ := data.2 w trivial
      by_cases e : x = a
      · subst x
        specialize bad w
        unfold strictAt at bad
        push Not at bad
        obtain ⟨y,hy,ne,le⟩ := bad
        exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,le_antisymm (data.1 _ hy w trivial) (eq.symm.trans_le le)⟩
      exact ⟨x,mem_erase.mpr ⟨e,hx⟩,eq⟩
    have e : dual (A.erase a) 0 = dual A 0 := by
      ext y
      exact ⟨fun h => ⟨h.1,fun x hx => valid reduced h (fun w => data.1 x hx w trivial)⟩,
        fun h => ⟨h.1,fun x hx => h.2 x (mem_of_mem_erase hx)⟩⟩
    rw [← e] at sub
    have eq := (saturate (card_erase_le.trans small) size sub).1
    have pos := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
    rw [card_erase_of_mem ha] at eq
    omega
  obtain ⟨p,hp⟩ := strict
  let v := fun n : ℕ => fun j => n*p j+1
  have ev (y : D → ℝ) (n : ℕ) : eval y (v n) = n * eval y p + ∑ j, y j := by
    simp [eval,v,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  have hu : ∀ᶠ n : ℕ in atTop, ∀ y ∈ A, y ≠ a → eval y (v n) < eval a (v n) := by
      apply A.eventually_all.mpr
      intro y hy
      by_cases e : y = a
      · exact Eventually.of_forall fun _ he => (he e).elim
      filter_upwards [Graviterra.Capacity.large (sub_pos.mpr (hp y hy e)) ((∑ j, a j) - ∑ j, y j)] with n hn
      intro _
      rw [ev,ev]
      linarith
  obtain ⟨n,hn⟩ := hu.exists
  exact ⟨v n,hn,fun j => Nat.succ_pos _⟩

#print axioms mandatory
end Graviterra.Facets
end

