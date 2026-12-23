module
public import TetraStereo.Proof

@[expose] public section
/-!
# Graviterra · Facet supports of an integral panel
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Finset
open Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {E : Finset (D → ℕ)} {H : (D → ℕ) → ℝ}
set_option maxHeartbeats 900000

open Filter
def P (H : (D → ℕ) → ℝ) : Set (D → ℝ) :=
  {x | ∀ w, eval x w ≤ H w}
def Cut (H : (D → ℕ) → ℝ) (p : D → ℕ) : Set (D → ℝ) :=
  {x | x ∈ P H ∧ eval x p = H p}
def along (x y : D → ℝ) (t : ℝ) := fun j => t*x j + (1-t)*y j

def ProperFace (H : (D → ℕ) → ℝ) (S : Set (D → ℝ)) :=
  S.Nonempty ∧ S ⊂ P H ∧ ∀ x ∈ P H, ∀ y ∈ P H, ∀ t : ℝ, 0 < t → t < 1 →
    (along x y t ∈ S ↔ x ∈ S ∧ y ∈ S)
def Facet (H : (D → ℕ) → ℝ) (S : Set (D → ℝ)) :=
  ProperFace H S ∧ ∀ T, ProperFace H T → S ⊆ T → S = T

theorem linear (x y : D → ℝ) (t : ℝ) (p : D → ℕ) :
    eval (along x y t) p = t*eval x p + (1-t)*eval y p := mix _ _ _ _

lemma inner (data : covers H Set.univ A) :
    ∃ x ∈ P H, ∀ p : D → ℕ, p ≠ 0 → eval x p < H p := by
  obtain ⟨a,ha,_⟩ := data.2 0 trivial
  let x := fun j => a j - 1
  have lt (j) : x j < a j := by unfold x; linarith
  refine ⟨x,fun v => (ev_mono (fun j => (lt j).le) v).trans (data.1 a ha v trivial),?_⟩
  intro p hp
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! h
    exact hp (funext fun j => Nat.eq_zero_of_le_zero (h j))
  exact (ev_strict (fun j => (lt j).le) (lt j) hj).trans_le (data.1 a ha p trivial)

lemma cut_proper (data : covers H Set.univ A) {p : D → ℕ} (hp : p ≠ 0) :
    ProperFace H (Cut H p) := by
  obtain ⟨a,ha,e⟩ := data.2 p trivial
  obtain ⟨z,zp,hz⟩ := inner data
  refine ⟨⟨a,fun w => data.1 a ha w trivial,e⟩,⟨fun _ h => h.1,fun h =>
    (hz _ hp).ne (h zp).2⟩,?_⟩
  intro x hx y hy t tp tl
  have lt := sub_pos.mpr tl
  constructor
  · rintro ⟨_,eq⟩
    rw [linear] at eq
    refine ⟨⟨hx,?_⟩,⟨hy,?_⟩⟩
    · apply (hx p).eq_or_lt.resolve_right
      intro ne
      linarith only [mul_lt_mul_of_pos_left ne tp,mul_le_mul_of_nonneg_left (hy p) lt.le,eq]
    apply (hy p).eq_or_lt.resolve_right
    intro ne
    linarith only [mul_lt_mul_of_pos_left ne lt,mul_le_mul_of_nonneg_left (hx p) tp.le,eq]
  rintro ⟨⟨_,e⟩,_,f⟩
  constructor
  · intro w
    rw [linear]
    linarith only [mul_le_mul_of_nonneg_left (hx w) tp.le,mul_le_mul_of_nonneg_left (hy w) lt.le]
  rw [linear,e,f]; ring

variable {S : Set (D → ℝ)}
lemma slack_all (face : ProperFace H S) (E : Finset (D → ℕ))
    (no : ∀ p ∈ E, ¬ S ⊆ Cut H p) :
    ∃ x ∈ S, ∀ p ∈ E, eval x p < H p := by
  induction E using Finset.induction_on with
  | empty => obtain ⟨x,hx⟩ := face.1; exact ⟨x,hx,by simp⟩
  | @insert p F _ ih =>
    obtain ⟨x,hx,sl⟩ := ih (fun w h => no w (mem_insert_of_mem h))
    obtain ⟨y,hy,ne⟩ := Set.not_subset.mp (no p (mem_insert_self _ _))
    have xp := face.2.1.1 hx
    have yp := face.2.1.1 hy
    have lt : eval y p < H p := lt_of_le_of_ne (yp p) (fun e => ne ⟨yp,e⟩)
    refine ⟨along x y (1/2), (face.2.2 _ xp _ yp _ (by norm_num) (by norm_num)).mpr ⟨hx,hy⟩,?_⟩
    intro w hw
    rw [linear]
    rcases mem_insert.mp hw with h|h
    · subst w; linarith only [xp p,lt]
    linarith only [sl w h,yp w]

lemma covered (rep : CompletePanel H E)
    (face : ProperFace H S) : ∃ p ∈ E, S ⊆ Cut H p := by
  by_contra! no
  obtain ⟨x,hx,sl⟩ := slack_all face E no
  obtain ⟨y,yp,ny⟩ := Set.not_subset.mp face.2.1.2
  let v := fun n : ℕ => along y x (-(n:ℝ)⁻¹)
  have ev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ E, eval (v n) p ≤ H p := by
    apply E.eventually_all.mpr
    intro p hp
    filter_upwards [eventually_ge_atTop 1, large (sub_pos.mpr (sl p hp))
      (eval y p - eval x p)] with n hn h
    have np : (0:ℝ) < n := by exact_mod_cast hn
    unfold v
    rw [linear]
    field_simp
    linarith
  obtain ⟨n,hn,n1⟩ := (ev.and (eventually_ge_atTop 1)).exists
  have np : (0:ℝ) < n := by exact_mod_cast n1
  have tp : 0 < 1/((n:ℝ)+1) := by positivity
  have tl : 1/((n:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have eq : along y (v n) (1/((n:ℝ)+1)) = x := by
    funext j
    simp only [v,along]
    field_simp
    ring
  apply ny
  exact ((face.2.2 _ yp _ (rep _ hn) _ tp tl).mp (by rwa [eq])).1
end Graviterra.Facets

