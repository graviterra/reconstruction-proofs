module
public import TetraStereo.Cube

@[expose] public section
/-!
# Graviterra · Restricting integer support inequalities to a face
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Ceiling
open Finset
variable {J : Type}
set_option maxHeartbeats 900000

abbrev Form (J : Type) := Pt J →ₗ[ℤ] ℤ

def hd (h : Head) : Form J where
  toFun x := dot h x.1
  map_add' := by intro x y; simp [dot]; ring
  map_smul' := by intro c x; simp [dot]; ring

def coord (i : Fin 5) : Form J where
  toFun x := x.1 i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def tail (j : J) : Form J where
  toFun x := x.2 j
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def τ (i : Label) (j : J) : Form J := sign i • tail j
@[simp] theorem hd_app (h : Head) (x : Pt J) : hd h x = dot h x.1 := rfl
@[simp] theorem coord_app (i : Fin 5) (x : Pt J) : coord i x = x.1 i := rfl
@[simp] theorem tail_app (j : J) (x : Pt J) : tail j x = x.2 j := rfl
theorem τ_app (i : Label) (j : J) (x : Pt J) : τ i j x = sign i * x.2 j := rfl

theorem liftBound {A : Set (Pt J)} (fin : A.Finite) (g f : Form J) (c b : ℤ)
    (lower : ∀ y ∈ A, c ≤ g y)
    (faceBound : ∀ y ∈ A, g y = c → b ≤ f y) :
    ∃ M : ℤ, ∀ y ∈ A, b + M*c ≤ f y + M*g y ∧
      (b + M*c = f y + M*g y → g y = c ∧ f y = b) := by
  classical
  let s := fin.toFinset
  let M : ℤ := 1 + ∑ z ∈ s, |b - f z|
  refine ⟨M, fun y hy => ?_⟩
  by_cases e : g y = c
  · have h := faceBound _ hy e
    rw [e]
    constructor
    · omega
    · intro h; exact ⟨rfl,by omega⟩
  have m : |b - f y| ≤ ∑ z ∈ s, |b - f z| :=
    Finset.single_le_sum (f := fun z => |b - f z|) (fun z _ => abs_nonneg _) (by simpa [s])
  have mp : 0 < M := by unfold M; have := abs_nonneg (b - f y); omega
  have mb : b - f y < M := by unfold M; have := le_abs_self (b - f y); omega
  have pos : c+1 ≤ g y := by have := lower _ hy; omega
  have z := mul_le_mul_of_nonneg_left pos mp.le
  have h : b + M*c < f y + M*g y := by nlinarith
  exact ⟨h.le,fun he => False.elim (h.ne he)⟩

theorem glue {A : Set (Pt J)} (fin : A.Finite) (g f : Form J)
    (lower : ∀ y ∈ A, 0 ≤ g y)
    (faceBound : ∀ y ∈ A, g y = 0 → 0 ≤ f y) :
    ∃ h : Form J, ∀ y ∈ A, 0 ≤ h y ∧ (h y = 0 ↔ g y = 0 ∧ f y = 0) := by
  obtain ⟨M,hM⟩ := liftBound fin g f 0 0 lower faceBound
  refine ⟨f + M • g,fun y hy => ?_⟩
  have h := hM y hy
  simp only [mul_zero,zero_add] at h
  simp only [LinearMap.add_apply, LinearMap.smul_apply,smul_eq_mul]
  exact ⟨h.1,fun e => h.2 e.symm,by rintro ⟨a,b⟩; rw [a,b,mul_zero,add_zero]⟩

theorem Hull.restrictTo {A : Set (Pt J)} {x : Pt J} (hx : Hull A x)
    (fin : A.Finite) (g : Form J) (c : ℤ) (lower : ∀ y ∈ A, c ≤ g y)
    (eq : g x = c) : Hull {y | y ∈ A ∧ g y = c} x := by
  intro f b hf
  obtain ⟨M,hM⟩ := liftBound fin g f c b lower (fun y hy e => hf y ⟨hy,e⟩)
  have h := hx (f + M • g) (b+M*c) (fun y hy => (hM y hy).1)
  simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,eq] at h
  omega

theorem Hull.upper {A : Set (Pt J)} {x : Pt J} (hx : Hull A x) (g : Form J)
    (b : ℤ) (hg : ∀ y ∈ A, g y ≤ b) : g x ≤ b :=
  neg_le_neg_iff.mp (show -b ≤ -g x from hx (-g) (-b) (fun y hy => neg_le_neg (hg y hy)))

theorem Hull.zero {A : Set (Pt J)} {x : Pt J} (hx : Hull A x)
    (hz : ∀ y ∈ A, y = 0) : x = 0 := by
  have h (f : Form J) : f x = 0 := le_antisymm
    (hx.upper f 0 (by intro y hy; rw [hz _ hy,map_zero]))
    (hx f 0 (by intro y hy; rw [hz _ hy,map_zero]))
  exact Prod.ext (funext fun i => h (coord i)) (funext fun j => h (tail j))

theorem bit (i : Label) {z : ℤ} (hz : z = 0 ∨ z = sign i) :
    0 ≤ sign i*z ∧ sign i*z ≤ 1 ∧ (sign i*z = 0 ↔ z = 0) ∧
    (sign i*z = 1 ↔ z = sign i) := by
  rcases (unary i).1 with e|e <;> rw [e] at hz ⊢ <;> simp <;> omega

def sumτ [Fintype J] (i : Label) : Form J := ∑ j, τ i j
theorem sum_bits [Fintype J] (i : Label) (x : Pt J)
    (h : ∀ j, x.2 j = 0 ∨ x.2 j = sign i) :
    0 ≤ sumτ i x ∧ (sumτ i x = 0 ↔ ∀ j, x.2 j = 0) := by
  have hn (j : J) (_ : j ∈ univ) : 0 ≤ τ i j x := (bit i (h j)).1
  simp only [sumτ,LinearMap.sum_apply]
  exact ⟨sum_nonneg hn,by rw [sum_eq_zero_iff_of_nonneg hn]; simp [(fun j => (bit i (h j)).2.2.1),τ_app]⟩

end Graviterra.Ceiling
