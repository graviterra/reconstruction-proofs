module
public import Mathlib.Algebra.Group.Subgroup.Ker
public import TetraStereo.Gaussian.AbstractPrediction
import Mathlib.Tactic.Linarith

/-!
# Graviterra · Reachability in complete ranked families

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Start with zero and repeatedly apply the output map to the part of an
observed experiment whose input is already reachable. A ranked upper
limit is invariant. Every observation-preserving mark gives the same
residual image on the reachable domain.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General.Reach

variable {E V : Type} [AddCommGroup E] [AddCommGroup V]

structure Rank (E : Type) [AddCommGroup E] where
  good : AddSubgroup E → Prop
  r : AddSubgroup E → ℝ
  base : good ⊥
  zero : r ⊥ = 0
  meet : ∀ {P Q}, good P → good Q → good (P ⊓ Q)
  join : ∀ {P Q}, good P → good Q → good (P ⊔ Q)
  strict : ∀ {P Q}, good P → good Q → P < Q → r P < r Q
  modular : ∀ {P Q}, good P → good Q → r (P ⊔ Q) + r (P ⊓ Q) = r P + r Q

structure Linear (M : Rank E) (N : Rank V) (f : E →+ V) : Prop where
  kernel : M.good f.ker
  image : ∀ {P}, M.good P → N.good (P.map f)
  pre : ∀ {Q}, N.good Q → M.good (Q.comap f)
  nullity : ∀ {P}, M.good P → M.r P = N.r (P.map f) + M.r (P ⊓ f.ker)

def part (P : AddSubgroup E) (B : E →+ V) (Z : AddSubgroup V) := P ⊓ Z.comap B

def chain (P : AddSubgroup E) (B A : E →+ V) : ℕ → AddSubgroup V
  | 0 => ⊥
  | n+1 => (part P B (chain P B A n)).map A

structure Limit (N : Rank V) (Y : ℕ → AddSubgroup V) (Z : AddSubgroup V) : Prop where
  named : ∀ n, N.good (Y n)
  good : N.good Z
  upper : ∀ n, Y n ≤ Z
  least : ∀ t : ℝ, (∀ n, N.r (Y n) ≤ t) → N.r Z ≤ t

variable {M : Rank E} {N : Rank V} {P Q : AddSubgroup E} {Z U : AddSubgroup V}
  {B A : E →+ V}

lemma Rank.mono (M : Rank E) (p : M.good P) (q : M.good Q) (h : P ≤ Q) :
    M.r P ≤ M.r Q := by
  rcases h.eq_or_lt with e|e
  · rw [e]
  exact (M.strict p q e).le

lemma Rank.identify (M : Rank E) (p : M.good P) (q : M.good Q) (h : P ≤ Q)
    (e : M.r Q ≤ M.r P) : P = Q :=
  h.eq_or_lt.resolve_right fun a => (M.strict p q a).not_ge e

lemma part_mono (P : AddSubgroup E) (B : E →+ V) (h : U ≤ Z) :
    part P B U ≤ part P B Z :=
  fun _ v => ⟨v.1,h v.2⟩

lemma chain_mono (P : AddSubgroup E) (B A : E →+ V) : Monotone (chain P B A) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih => exact AddSubgroup.map_mono (part_mono _ _ ih)

lemma Linear.part_good (b : Linear M N B) (p : M.good P) (z : N.good Z) :
    M.good (part P B Z) := M.meet p (b.pre z)

lemma Linear.difference (b : Linear M N B) (p : M.good P) (q : M.good Q) (h : P ≤ Q) :
    N.r (Q.map B) - N.r (P.map B) ≤ M.r Q - M.r P := by
  have t := M.mono (M.meet p b.kernel) (M.meet q b.kernel) (inf_le_inf h (le_refl _))
  linarith only [t,b.nullity p,b.nullity q]

lemma Linear.restricted (b : Linear M N B) (p : M.good P) (z : N.good Z) :
    N.r (P.map B ⊔ Z) - N.r Z = M.r P - M.r (part P B Z) := by
  have eq : (part P B Z).map B = P.map B ⊓ Z := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,hx.2⟩
    rintro ⟨⟨x,hx,rfl⟩,hz⟩
    exact ⟨x,⟨hx,hz⟩,rfl⟩
  have ker : part P B Z ⊓ B.ker = P ⊓ B.ker := by
    ext x
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    rintro ⟨hx,e⟩
    have k : B x = 0 := e
    exact ⟨⟨hx,show B x ∈ Z by rw [k]; exact Z.zero_mem⟩,e⟩
  have r := b.nullity (b.part_good p z)
  rw [eq,ker] at r
  linarith only [b.nullity p,r,N.modular (b.image p) z]

lemma Linear.contract (b : Linear M N B) (p : M.good P) (u : N.good U)
    (z : N.good Z) (h : U ≤ Z) :
    M.r (part P B Z) - M.r (part P B U) ≤ N.r Z - N.r U := by
  have t := N.mono (N.join (b.image p) u) (N.join (b.image p) z)
    (sup_le_sup (le_refl _) h)
  linarith only [t,b.restricted p z,b.restricted p u]

lemma Limit.dense {Y : ℕ → AddSubgroup V} (l : Limit N Y Z)
    (u : N.good U) (h : ∀ n, Y n ≤ U) : Z ≤ U := by
  have e := N.identify (N.meet l.good u) l.good inf_le_left
    (l.least _ fun n => N.mono (l.named n) (N.meet l.good u) (le_inf (l.upper n) (h n)))
  exact e.symm.le.trans inf_le_right

lemma Limit.invariant (l : Limit N (chain P B A) Z)
    (p : M.good P) (b : Linear M N B) (a : Linear M N A) :
    (part P B Z).map A = Z := by
  let Y := chain P B A
  have t := b.part_good p l.good
  have le : Z ≤ (part P B Z).map A := by
    apply l.dense (a.image t)
    rintro (_|n)
    · exact bot_le
    exact AddSubgroup.map_mono (part_mono P B (l.upper n))
  apply Eq.symm
  apply N.identify l.good (a.image t) le
  have r : N.r Z ≤ N.r Z + N.r Z - N.r ((part P B Z).map A) := by
    apply l.least
    intro n
    have i := a.difference (b.part_good p (l.named n)) t (part_mono P B (l.upper n))
    have j : N.r ((part P B (Y n)).map A) ≤ N.r Z :=
      N.mono (l.named (n+1)) l.good (l.upper (n+1))
    unfold Y at j
    linarith only [i,j,b.contract p (l.named n) l.good (l.upper n)]
  linarith only [r]

lemma Limit.residual (l : Limit N (chain P B A) Z)
    (p : M.good P) (b : Linear M N B) (a : Linear M N A) (T : V →+ V)
    (mark : Linear M N (A - T.comp B))
    (stable : ∀ n, ∀ v ∈ chain P B A n, T v ∈ chain P B A n)
    (keep : ∀ v ∈ Z, T v ∈ Z) :
    (part P B Z).map (A - T.comp B) = Z := by
  let R := (part P B Z).map (A - T.comp B)
  refine le_antisymm ?_ (l.dense (mark.image (b.part_good p l.good)) ?_)
  · rintro _ ⟨x,hx,rfl⟩
    have h : A x ∈ Z := (l.invariant p b a).le ⟨x,hx,rfl⟩
    exact Z.sub_mem h (keep _ hx.2)
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rintro _ ⟨x,hx,rfl⟩
    have u : A x - T (B x) ∈ R := ⟨x,part_mono P B (l.upper n) hx,rfl⟩
    have v : T (B x) ∈ R := ih (stable n _ hx.2)
    simpa only [sub_add_cancel] using R.add_mem u v

#print axioms Limit.invariant
#print axioms Limit.residual

end Graviterra.General.Reach
end
