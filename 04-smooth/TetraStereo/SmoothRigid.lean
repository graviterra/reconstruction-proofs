module
public import TetraStereo.SmoothCone

/-!
# Graviterra · Pairwise inequivalence of the three configurations
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

@[expose] public section
namespace Graviterra.Models
open Replication.Descent
open Replication.Fourteen (P row dot val4 axis ones len length4)
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

lemma image_of_anchor (k : Fin 3) (x : P) (hx : q - x ∈ D k)
    (cost : len x = 1) : ∃ j, x = axis j := by
  have h : ∀ k y, dot ones (q - digit k y) = 1 →
      ∃ j, ∀ l, (q - digit k y) l = axis j l := by decide
  obtain ⟨i,hi⟩ := hx
  have eq : q - digit k i = x := by rw [hi,sub_sub_cancel]
  obtain ⟨j,r⟩ := h k i (by rw [eq,← val4]; exact cost)
  exact ⟨j,eq.symm.trans (funext r)⟩

lemma decomp (x : P) : x =
    x 0 • axis 0 + x 1 • axis 1 + x 2 • axis 2 + x 3 • axis 3 := by
  funext i
  fin_cases i <;> simp [axis]

lemma perm_test : ∀ a b c d : Fin 4,
    (∀ i, ((3:ℤ) • axis a + (7:ℤ) • axis b + (9:ℤ) • axis c + (11:ℤ) • axis d) i = q i) →
    a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by decide

/-- Even a cost-preserving linear inclusion between two displayed sets
forces equality in their sorted edge coordinates. -/
theorem rigidity {k l : Fin 3} (F : P →ₗ[ℤ] P) (cost : ∀ x, len (F x) = len x)
    (inc : ∀ x ∈ D k, F x ∈ D l) : k = l ∧ ∀ x, F x = x := by
  have top : F q = q := by
    by_contra ne
    have h : len (F q) < len q := maximum l _ (inc q (top_mem k)) ne
    rw [cost] at h
    exact (lt_irrefl _ h)
  have image (i) : ∃ j, F (axis i) = axis j := by
    have h := inc _ (anchors k i)
    rw [map_sub,top] at h
    have one : ∀ i, dot ones (axis i) = 1 := by decide
    exact image_of_anchor l _ h ((cost _).trans ((val4 _ _).trans (one i)))
  choose s hs using image
  have action (x : P) :
      F x = x 0 • axis (s 0) + x 1 • axis (s 1) + x 2 • axis (s 2) + x 3 • axis (s 3) := by
    exact (congrArg F (decomp x)).trans (by simp only [map_add,map_smul,hs])
  have w := (action q).symm.trans top
  obtain ⟨e₀,e₁,e₂,e₃⟩ := perm_test (s 0) (s 1) (s 2) (s 3) (congrFun w)
  have idF (x : P) : F x = x := by
    rw [action,e₀,e₁,e₂,e₃]
    exact (decomp x).symm
  refine ⟨?_,idF⟩
  have disc : ∀ k l, (∃ j, ∀ b, digit l j b = contact k 6 b) →
      (∃ j, ∀ b, digit l j b = contact k 8 b) → k = l := by decide
  have test (i : Fin 14) : ∃ j, ∀ b, digit l j b = contact k i b := by
    obtain ⟨j,h⟩ := inc _ (contact_mem k i)
    exact ⟨j,congrFun (h.trans (idF _))⟩
  exact disc k l (test 6) (test 8)

theorem inequivalent (k l : Fin 3) :
    (∃ F : P ≃ₗ[ℤ] P, (∀ x, len (F x) = len x) ∧ F '' D k = D l) ↔ k = l := by
  constructor
  · rintro ⟨F,h,e⟩
    exact (rigidity (k := k) (l := l) F.toLinearMap h (fun x hx => by
      rw [← e]; exact ⟨x,hx,rfl⟩)).1
  rintro rfl
  exact ⟨LinearEquiv.refl ℤ P,fun _ => rfl,by exact Set.image_id _⟩

#print axioms rigidity
#print axioms inequivalent

end Graviterra.Models
