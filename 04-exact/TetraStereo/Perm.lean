module
public import TetraStereo.Orbits

/-!
# Graviterra · Transport of a fixed contact family by a stabilizer
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The one-step arguments below specialize the private lemmas in Orbits.
The new conclusion keeps track of the image of the whole family.
-/

@[expose] public section
namespace Graviterra.Four
open Finset

def moved (s : List ℕ) (x : Q) := s.foldr flip x

def Ready (N a b : ℕ) (U : Finset Q) := Clean N U ∧ (∀ x ∈ U, wt x ≤ N) ∧
    ∀ p : ℕ, 0 < p → p < 16 → p ≠ a → p ≠ b → ∃ x ∈ U, code x = p

namespace MoveProof

private lemma twice (n) (x : Q) : flip n (flip n x) = x := by
  simp only [flip]
  split_ifs <;> rfl

private lemma weight (n) (x : Q) : wt (flip n x) = wt x := by
  simp only [flip]
  split_ifs <;> simp only [wt] <;> omega

private lemma transform (n N : ℕ) (U : Finset Q) (h : Clean N U) :
    Clean N (U.image (flip n)) := by
  intro x small cap
  obtain ⟨f,neg,add,mul,nn,strict⟩ := h (flip n x) (by rwa [weight]) (by rwa [weight])
  refine ⟨f ∘ flip n,neg,?_,?_,?_,?_⟩
  · intro u v
    have eq : flip n (plus u v) = plus (flip n u) (flip n v) := by
      simp only [flip]
      split_ifs <;> rfl
    simp only [Function.comp_apply,eq,add]
  · intro c u
    have eq : flip n (times c u) = times c (flip n u) := by
      simp only [flip]
      split_ifs <;> rfl
    simp only [Function.comp_apply,eq,mul]
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    simpa only [Function.comp_apply,twice] using nn u hu
  intro p hp q hq diff
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  simpa only [Function.comp_apply,twice] using
    strict u hu v hv (fun e => diff (congrArg (flip n) e))

private lemma acts (n) (x : Q) : code (flip n x) = act n (code x) := by
  have t : digit (code x) = Q.mk (x.a%2) (x.b%2) (x.c%2) (x.d%2) := by
    simp only [digit,code]
    congr 1 <;> omega
  rw [act,t]
  simp only [flip]
  split_ifs <;> simp [code]

private lemma inv (n c : ℕ) (lo : 0 < c) (hi : c < 16) :
    0 < act n c ∧ act n c < 16 ∧ act n (act n c) = c := by
  have e : code (digit c) = c := by simp only [code,digit]; omega
  have e' : act n (act n c) = c := by
    change act n (code (flip n (digit c))) = c
    rw [←acts,twice,e]
  have nz : act n c ≠ 0 := by
    intro eq
    have z : act n 0 = 0 := by
      simp only [act,flip]
      split_ifs <;> rfl
    rw [eq,z] at e'
    omega
  refine ⟨Nat.pos_of_ne_zero nz,?_,e'⟩
  unfold act code
  omega

private theorem transport {N a b : ℕ} {U : Finset Q} (n : ℕ) (h : Ready N a b U) :
    Ready N (act n a) (act n b) (U.image (flip n)) := by
  obtain ⟨ok,cost,live⟩ := h
  refine ⟨transform n N U ok,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [weight]
    exact cost u hu
  intro p lo hi na nb
  obtain ⟨s,t,e⟩ := inv n p lo hi
  obtain ⟨x,hx,eq⟩ := live _ s t
    (fun f => na (e.symm.trans (congrArg (act n) f)))
    (fun f => nb (e.symm.trans (congrArg (act n) f)))
  exact ⟨flip n x,mem_image_of_mem _ hx,by rw [acts,eq,e]⟩

private theorem all_moves {N a b : ℕ} {U : Finset Q} (h : Ready N a b U) (s : List ℕ) :
    Ready N (orderCode s a) (orderCode s b) (U.image (moved s)) := by
  induction s with
  | nil => rw [show moved [] = id from rfl, image_id]; exact h
  | cons n s ih =>
    have e : moved (n::s) = flip n ∘ moved s := rfl
    rw [e,← image_image]
    exact transport n ih

private lemma code_moved (s) (x : Q) : code (moved s x) = orderCode s (code x) := by
  induction s with
  | nil => rfl
  | cons n s ih =>
    change code (flip n (moved s x)) = act n (orderCode s (code x))
    rw [acts,ih]

end MoveProof
open MoveProof

theorem moved_ready {N a b : ℕ} {U : Finset Q} (h : Ready N a b U) (s : List ℕ)
    (ab : (moved s (digit a) = digit a ∧ moved s (digit b) = digit b) ∨
          (moved s (digit a) = digit b ∧ moved s (digit b) = digit a))
    (ha : a < 16) (hb : b < 16) : Ready N a b (U.image (moved s)) := by
  have da : code (digit a) = a := by simp only [code,digit]; omega
  have db : code (digit b) = b := by simp only [code,digit]; omega
  have k := all_moves h s
  have ca := code_moved s (digit a)
  have cb := code_moved s (digit b)
  rw [da] at ca
  rw [db] at cb
  rw [← ca,← cb] at k
  rcases ab with ⟨f,g⟩|⟨f,g⟩
  · rwa [f,g,da,db] at k
  rw [f,g,da,db] at k
  exact ⟨k.1,k.2.1,fun p lo hi na nb => k.2.2 p lo hi nb na⟩

#print axioms moved_ready
end Graviterra.Four

