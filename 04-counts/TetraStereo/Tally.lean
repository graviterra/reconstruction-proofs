module
public import TetraStereo.Residue0
public import TetraStereo.Residue1
public import TetraStereo.Residue2
public import TetraStereo.Residue3
public import TetraStereo.Residue4
public import TetraStereo.Residue5
public import TetraStereo.Residue6
public import TetraStereo.Residue7
public import TetraStereo.Residue8
public import TetraStereo.Residue9
public import TetraStereo.Residue10
public import TetraStereo.Residue11
public import TetraStereo.Residue12
public import TetraStereo.Residue13
public import TetraStereo.Residue14
public import TetraStereo.Residue15
public import TetraStereo.Residue16
public import TetraStereo.Residue17
public import TetraStereo.Residue18
public import TetraStereo.Residue19
public import TetraStereo.Residue20
@[expose] public section
/-! Graviterra · Scaled residue frames. -/
namespace Graviterra.Simple
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def residual : List ℕ := ((((group0 ++ group1) ++ (group2 ++ (group3 ++ group4))) ++ ((group5 ++ group6) ++ (group7 ++ (group8 ++ group9)))) ++ (((group10 ++ group11) ++ (group12 ++ (group13 ++ group14))) ++ ((group15 ++ (group16 ++ group17)) ++ (group18 ++ (group19 ++ group20)))))
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
def solo (c : Cert) : Bool := c.i == c.j && c.next.isEmpty
def pair (c : Cert) : Bool := c.i != c.j && !c.next.isEmpty

theorem combine {l r : List ℕ} {s t : List Cert}
    (h : test l s = true) (g : test r t = true) : test (l ++ r) (s ++ t) = true := by
  induction l generalizing s with
  | nil => cases s with
    | nil => exact g
    | cons => simp [test] at h
  | cons a l ih => cases s with
    | nil => simp [test] at h
    | cons c s =>
      rw [test, Bool.and_eq_true] at h
      simp only [List.cons_append, test, Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

def allProofs := ((((proofs0 ++ proofs1) ++ (proofs2 ++ (proofs3 ++ proofs4))) ++ ((proofs5 ++ proofs6) ++ (proofs7 ++ (proofs8 ++ proofs9)))) ++ (((proofs10 ++ proofs11) ++ (proofs12 ++ (proofs13 ++ proofs14))) ++ ((proofs15 ++ (proofs16 ++ proofs17)) ++ (proofs18 ++ (proofs19 ++ proofs20)))))

theorem slot_tally : ∃ cs : List Cert, test residual cs = true ∧
    cs.length = 1028 ∧ (cs.filter solo).length = 1023 ∧ (cs.filter pair).length = 5 := by 
  refine ⟨allProofs, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  exact (combine (combine (combine (combine accepts0 accepts1) (combine accepts2 (combine accepts3 accepts4))) (combine (combine accepts5 accepts6) (combine accepts7 (combine accepts8 accepts9)))) (combine (combine (combine accepts10 accepts11) (combine accepts12 (combine accepts13 accepts14))) (combine (combine accepts15 (combine accepts16 accepts17)) (combine accepts18 (combine accepts19 accepts20)))))

end Graviterra.Simple

namespace Graviterra.Smooth
structure Q where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def interval (a b : ℕ) := (List.range (b+1-a)).map (a+·)

def tops :=
  (interval 2 7).flatMap fun a =>
  (interval a ((30-a)/3)).flatMap fun b =>
  (interval b ((30-a-b)/2)).flatMap fun c =>
  (interval c (30-a-b-c)).map fun d => Q.mk a b c d

set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
theorem box_tally : tops.length = 973 := by decide +kernel
end Graviterra.Smooth
