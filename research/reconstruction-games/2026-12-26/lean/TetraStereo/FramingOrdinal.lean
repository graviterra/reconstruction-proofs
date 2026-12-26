module
public import TetraStereo.FramingFlow
public import TetraStereo.SpectralTwoSharp
/-! # Graviterra · A strongly connected sufficient test and an exact two-rival test

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Flow
variable {d k l : ℕ}

open Prefixes
variable {g f : Gaps d k} {x : Word d} {B : ℤ}

def straddles (g : Gaps d k) := ∀ i, (∃ a, g a i < 0) ∧ ∃ b, 0 < g b i

theorem strong (h : straddles g) (hc : ∀ a b, Relation.ReflTransGen (linked g) a b)
    (hx : ∀ i, 0 < x i) : fixed g x (fun _ => 1) := by
  rw [invariant hx]
  let A i := combine (fun _ => 1) (col g i) (fun _ _ => 1)
  have hA (i) : rank (col g i) (A i) ∧ ∑ a, A i a = 0 := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h i
    have hp : (side (col g i)).Nonempty := ⟨b,(onside _).mpr hb⟩
    have hn : (side (-col g i)).Nonempty := ⟨a,(onside _).mpr (neg_pos.mpr ha)⟩
    simpa only [A,one_mul] using
      reconstruct (μ:=fun _ => 1) (fun _ => zero_lt_one) hp hn
        (c:=fun _ _ => 1) (fun _ _ _ _ => zero_lt_one)
  have e : ∑ a, (∑ i, A i a) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun i _ => (hA i).2
  obtain ⟨F,hf,he,ho⟩ := route hc e
  refine ⟨fun i j => A i j+F i j,fun i => ?_,fun a => ?_,fun i a b h' => ?_⟩
  · simp only [one_mul,sum_add_distrib,hf,(hA i).2,zero_add]
  · rw [sum_add_distrib,he,add_neg_cancel]
  · have hh := add_lt_add_of_lt_of_le ((hA i).1 a b h')
      (ho i a b (by rwa [ext_col,ext_col]))
    cases a <;> cases b <;> simp only [Option.elim_some,Option.elim_none,add_zero] at hh ⊢ <;>
      exact hh

theorem both_sides (hs : ∀ i, Function.Injective (ext g i))
    (hh : respects g f) (h : isolates f x B) (hd : 0 < d) (hb : size x+1 ≤ B) :
    straddles g ∧ ∀ a, ∃ i, 0 < g a i := by
  have flip : respects f g := by
    intro i a b h'
    rcases lt_trichotomy (ext g i a) (ext g i b) with hl|he|hr
    · exact hl
    · exact (h'.ne (congrArg (ext f i) (hs i he))).elim
    · exact (h'.not_ge (hh i b a hr).le).elim
  refine ⟨fun i => ?_,fun a => ?_⟩
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h.signs hd hb i
    exact ⟨⟨a,flip i (some a) none ha⟩,⟨b,flip i none (some b) hb⟩⟩
  · obtain ⟨i,hi⟩ := h.favorable a
    exact ⟨i,flip i none (some a) hi⟩

theorem two {g : Gaps d 1} (h : straddles g) (hf : ∀ a, ∃ i, 0 < g a i)
    (hx : ∀ i, 0 < x i) : EqTest g x := by
  refine equilibrium.mpr ⟨_,fun _ => zero_lt_one,strong h ?_ hx⟩
  intro a b
  by_cases ha : a = b
  · subst b;exact .refl
  have cases₂ (j : Idx 1) : j = a ∨ j = b := by
    have hh (r : Idx 1) : r = none ∨ r = some 0 := by
      cases r with
      | none => exact Or.inl rfl
      | some i => exact Or.inr (congrArg some (Subsingleton.elim i 0))
    have := hh j; have := hh a;have := hh b;grind
  obtain ⟨i,hi⟩ := hf b
  obtain ⟨c,hc⟩ := (h i).1
  have e := (cases₂ c).resolve_right (fun eq => by subst c; exact hi.not_ge hc.le)
  subst c
  refine .single ⟨i,hc,hi,fun j => ?_⟩
  unfold col
  rcases cases₂ j with rfl|rfl <;> constructor <;> omega

theorem two_iff {g : Gaps d 1} (hs : ∀ i, Function.Injective (ext g i))
    (hx : ∀ i, 0 < x i) (hd : 0 < d) (hb : size x+1 ≤ B) :
    (∃ f, respects g f ∧ isolates f x B) ↔ straddles g ∧ ∀ a, ∃ i, 0 < g a i := by
  constructor
  · rintro ⟨f,ho,h⟩;exact both_sides hs ho h hd hb
  · rintro ⟨h,hf⟩
    obtain ⟨_,_,hh⟩ := Framing.upper (two h hf hx) hx zero_lt_one hd
    obtain ⟨f,ho,h',_⟩ := hh B (by omega)
    exact ⟨f,ho,h'⟩

end Graviterra.Isolation.Flow
