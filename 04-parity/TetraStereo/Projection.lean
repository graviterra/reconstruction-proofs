module
public import TetraStereo.Helpers

@[expose] public section
/-!
# Graviterra · Projecting the lattice hull and bounding its fibers
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ceiling
open Finset
variable {J : Type}
set_option maxHeartbeats 900000

theorem bounds (k : Label) (h : k.val < 34) :
    0 ≤ p k 0 ∧ p k 0 ≤ 2 ∧ 1 ≤ p k 1 ∧ p k 1 ≤ 3 ∧
      1 ≤ p k 2 ∧ p k 2 ≤ 3 ∧ 0 ≤ p k 3 ∧ p k 3 ≤ 2 ∧ 0 ≤ p k 4 ∧ p k 4 ≤ 3 ∧
      16 ≤ dot H (p k) ∧ dot H (p k) ≤ 30 ∧
      (dot H (p k) = 30 → 0 ≤ p k 4 - p k 3 ∧ (p k 4 = p k 3 → k = 30)) :=
  (unary k).2.2.2.2.2 h

theorem projection (fin : (D J).Finite) {x : Pt J} (hx : Hull (D J) x) (ne : x ≠ 0) :
    ∃ i : Label, x.1 = p i := by
  have lo0 : 0 ≤ x.1 0 := hx (coord 0) 0 (by
    rintro y (rfl|⟨k,e,h⟩)
    · exact le_rfl
    rw [coord_app,e]
    have := bounds k h.1
    omega)
  have hi0 : x.1 0 ≤ 2 := hx.upper (coord 0) _ (by
    rintro y (rfl|⟨k,e,h⟩)
    · change (0:ℤ) ≤ _; decide
    rw [coord_app,e]
    have := bounds k h.1
    omega)
  have lo1 : 0 ≤ x.1 1 := hx (coord 1) 0 (by
    rintro y (rfl|⟨k,e,h⟩)
    · exact le_rfl
    rw [coord_app,e]
    have := bounds k h.1
    omega)
  have hi1 : x.1 1 ≤ 3 := hx.upper (coord 1) _ (by
    rintro y (rfl|⟨k,e,h⟩)
    · change (0:ℤ) ≤ _; decide
    rw [coord_app,e]
    have := bounds k h.1
    omega)
  have pos1 : x.1 1 ≠ 0 := by
    intro ez
    apply ne
    apply (hx.restrictTo fin (coord 1) 0 _ ez).zero
    · rintro y ⟨(ey|⟨k,e,h⟩),z⟩
      · exact ey
      rw [coord_app,e] at z
      have := bounds k h.1
      omega
    · rintro y (rfl|⟨k,e,h⟩)
      · exact le_rfl
      rw [coord_app,e]
      have := bounds k h.1
      omega
  have lo2 : 0 ≤ x.1 2 := hx (coord 2) 0 (by
    rintro y (rfl|⟨k,e,h⟩)
    · exact le_rfl
    rw [coord_app,e]
    have := bounds k h.1
    omega)
  have hi2 : x.1 2 ≤ 3 := hx.upper (coord 2) _ (by
    rintro y (rfl|⟨k,e,h⟩)
    · change (0:ℤ) ≤ _; decide
    rw [coord_app,e]
    have := bounds k h.1
    omega)
  have pos2 : x.1 2 ≠ 0 := by
    intro ez
    apply ne
    apply (hx.restrictTo fin (coord 2) 0 _ ez).zero
    · rintro y ⟨(ey|⟨k,e,h⟩),z⟩
      · exact ey
      rw [coord_app,e] at z
      have := bounds k h.1
      omega
    · rintro y (rfl|⟨k,e,h⟩)
      · exact le_rfl
      rw [coord_app,e]
      have := bounds k h.1
      omega
  have lo3 : 0 ≤ x.1 3 := hx (coord 3) 0 (by
    rintro y (rfl|⟨k,e,h⟩)
    · exact le_rfl
    rw [coord_app,e]
    have := bounds k h.1
    omega)
  have hi3 : x.1 3 ≤ 2 := hx.upper (coord 3) _ (by
    rintro y (rfl|⟨k,e,h⟩)
    · change (0:ℤ) ≤ _; decide
    rw [coord_app,e]
    have := bounds k h.1
    omega)
  have lo4 : 0 ≤ x.1 4 := hx (coord 4) 0 (by
    rintro y (rfl|⟨k,e,h⟩)
    · exact le_rfl
    rw [coord_app,e]
    have := bounds k h.1
    omega)
  have hi4 : x.1 4 ≤ 3 := hx.upper (coord 4) _ (by
    rintro y (rfl|⟨k,e,h⟩)
    · change (0:ℤ) ≤ _; decide
    rw [coord_app,e]
    have := bounds k h.1
    omega)

  have bh : dot H x.1 ≤ 30 := hx.upper (hd H) _ (by
    rintro y (rfl|⟨k,e,h⟩)
    · rw [map_zero]; decide
    rw [hd_app,e]
    have := bounds k h.1
    omega)
  have bp : ∀ j, 0 ≤ dot (panel j) x.1 := by
    intro j
    apply hx (hd (panel j)) 0
    rintro y (rfl|⟨k,e,h⟩)
    · rw [map_zero]
    rw [hd_app,e]
    exact supporting k h.1 j
  let a : Fin 3 := ⟨(x.1 0).toNat,by omega⟩
  let b : Fin 3 := ⟨(x.1 1 - 1).toNat,by omega⟩
  let c : Fin 3 := ⟨(x.1 2 - 1).toNat,by omega⟩
  let u : Fin 3 := ⟨(x.1 3).toNat,by omega⟩
  let v : Fin 4 := ⟨(x.1 4).toNat,by omega⟩
  have eq : ![(a.val:ℤ),b.val+1,c.val+1,u.val,v.val] = x.1 := by
    funext k
    fin_cases k <;> simp [a,b,c,u,v] <;> omega
  have h := box a b c u v
  dsimp only at h
  rw [eq] at h
  obtain ⟨i,hi⟩ := h bh bp
  exact ⟨i,funext hi⟩

def active (J : Type) (i : Label) : Set (Pt J) := {y | y ∈ D J ∧ hd (face i) y = 0}
theorem on_face {i : Label} {y : Pt J} (e : y.1 = p i) : hd (face i) y = 0 := by
  rw [hd_app,e,(unary i).2.1]

theorem lower_face (i : Label) : ∀ y ∈ D J, 0 ≤ hd (face i) y := by
  rintro y (rfl|⟨k,e,h⟩)
  · rw [map_zero]
  rw [hd_app,e]
  exact (faces i k h.1).1

theorem digit_face {i : Label} (hi : i ≠ 30) {y : Pt J} (hy : y ∈ active J i) :
    (∀ j, y.2 j = 0 ∨ y.2 j = sign i) ∧ (frozen i → ∀ j, y.2 j = 0) := by
  rcases hy with ⟨rfl|⟨k,e,h⟩,z⟩
  · exact ⟨fun _ => Or.inl rfl,fun _ _ => rfl⟩
  rw [hd_app,e] at z
  obtain ⟨ss,fr,_⟩ := (faces i k h.1).2 z
  refine ⟨?_,fun f => h.2.2.1 (fr f)⟩
  by_cases fk : frozen k
  · exact fun j => Or.inl (h.2.2.1 fk j)
  rw [ss hi fk]
  exact h.2.1

theorem transfer {i : Label} {A : Set (Pt J)} {x : Pt J} (hx : Hull A x)
    (h : ∀ y ∈ A, ∀ j, y.2 j = 0 ∨ y.2 j = sign i) :
    ∀ j, x.2 j = 0 ∨ x.2 j = sign i := by
  intro j
  have lo : 0 ≤ sign i * x.2 j := hx (τ i j) _ (fun y hy => (bit i (h y hy j)).1)
  have hi : sign i * x.2 j ≤ 1 := hx.upper (τ i j) _ (fun y hy => (bit i (h y hy j)).2.1)
  rcases (unary i).1 with e|e <;> rw [e] at lo hi ⊢ <;> simp at lo hi <;> omega

end Graviterra.Ceiling
