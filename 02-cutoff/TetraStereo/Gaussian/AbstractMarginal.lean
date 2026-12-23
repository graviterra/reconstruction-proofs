module
public import TetraStereo.Gaussian.AbstractHistory

/-!
# Graviterra · Lower and upper bounds on each extra history entry
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The zero-rate reference cannot cost more than the rank lost by
deleting the final entry. Conversely the shifted residual of every
history lies in the preceding hull. Its kernel consists of the
accepted trajectories, whose first entries determine their rank.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach.Signal
variable {W : Type} [AddCommGroup W] {S : System W} {K : Type} {X U : W →+ W} {n : ℕ}

lemma on_path (P : AddSubgroup (K × Fin (n+2) → W)) (T : W →+ W) :
    witness P (shorten n) (shift n) T = P ⊓ parallel K (track T n) := by
  ext v
  have h : (select W (shift n (K := K)) - (diag T _).comp (select W (shorten n (J := K)))) v = 0 ↔
      v ∈ parallel K (track T n) := by
    rw [AddMonoidHom.sub_apply,sub_eq_zero]
    constructor
    · intro a j
      change (back W n - (diag T _).comp (front W n)) (slice W j v) = 0
      rw [AddMonoidHom.sub_apply,sub_eq_zero]
      exact funext fun i => congrFun a (j,i)
    intro a
    funext ⟨j,i⟩
    have e : (back W n - (diag T _).comp (front W n)) (slice W j v) = 0 := a j
    rw [AddMonoidHom.sub_apply,sub_eq_zero] at e
    exact congrFun e i
  exact and_congr_right fun _ => h

variable [Fintype K] {F : Family W K}

lemma registered (t : Mark S X) (F : Family W K) (n : ℕ) :
    F X ≤ accepted X n (hull S F (n+1)) :=
  fun _ hx => (accepted_iff _ _ _ _).mpr (generates F t.preserve hx _)

lemma acceptance (c : Decreasing S) (t : Mark S X) (g : (S.R _).good (F X)) (n : ℕ) :
    score S F X ≤ (S.R _).r (accepted X n (hull S F (n+1))) :=
  (S.R _).mono g ((S.coord _).image ((S.R _).meet ((S.D _).named (named c F _))
    (S.parallel_rank K (t.named _)).1)) (registered t F n)

lemma base_lower (c : Decreasing S) (t : Mark S X) (g : (S.R _).good (F X)) :
    score S F X ≤ size S F 0 := by
  let f := pos (J := K) (0 : Fin 1)
  have h : F X ≤ (hull S F 0).map (select W f) :=
    fun _ hx => ⟨_,generates F t.preserve hx _,rfl⟩
  have p := (S.D _).named (named c F 0)
  have b := (S.coord f).nullity p
  have k := (S.R _).mono (S.R _).base ((S.R _).meet p (S.coord f).kernel) bot_le
  rw [(S.R _).zero] at k
  exact ((S.R _).mono g ((S.coord f).image p) h).trans ((le_add_of_nonneg_right k).trans b.ge)

def added (S : System W) (F : Family W K) (n : ℕ) :=
  (S.R _).r (hull S F (n+1) ⊓ (select W (shorten n)).ker)

lemma split (c : Decreasing S) (F : Family W K) (n : ℕ) :
    size S F (n+1) = size S F n + added S F n := by
  have b := (S.coord (shorten n)).nullity ((S.D _).named (named c F (n+1)))
  rw [prefix_eq c F n] at b
  exact b

lemma marginal_lower (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (g : (S.R _).good (F U)) (n : ℕ) : score S F U ≤ added S F n := by
  have h := named c F (n+1)
  let d := Run.make h (shorten n) (shift n)
  have b : (S.R _).r (witness (hull S F (n+1)) (shorten n) (shift n) U) ≤ added S F n :=
    (Run.experiment u u e d).free
  rw [on_path,← u.trajectory_rank h] at b
  exact (acceptance c u g n).trans b

lemma lower (c : Decreasing S) (u : Mark S U) (e : prediction S U = 0)
    (g : (S.R _).good (F U)) (n : ℕ) : ((n:ℝ)+1) * score S F U ≤ size S F n := by
  induction n with
  | zero => simpa using base_lower c u g
  | succ n h =>
    rw [Nat.cast_succ,add_mul,one_mul,split c F n]
    exact add_le_add h (marginal_lower c u e g n)

lemma marginal_upper (c : Decreasing S) (u : Mark S U) (F : Family W K) (n : ℕ) :
    added S F n ≤ (S.R _).r (accepted U n (hull S F (n+1))) := by
  let R := hull S F (n+1)
  let B := select W (shorten n (J := K))
  let A := select W (shift n (K := K))
  let M := A - (diag U _).comp B
  have p := named c F (n+1)
  have t := named c F n
  have h : R.map M ≤ hull S F n := by
    rintro _ ⟨v,hv,rfl⟩
    exact (hull S F n).sub_mem (suffix c F n ⟨_,hv,rfl⟩)
      (u.preserve t _ ((prefix_eq c F n).le ⟨_,hv,rfl⟩))
  have a := u.linear (shorten n (J := K)) (shift n)
  have k := (S.R _).mono (a.image ((S.D _).named p)) ((S.D _).named t) h
  have eq : size S F (n+1) = (S.R _).r (R.map M) +
      (S.R _).r (witness R (shorten n) (shift n) U) := a.nullity ((S.D _).named p)
  rw [on_path,← u.trajectory_rank p,split c F n] at eq
  change (S.R _).r (R.map M) ≤ size S F n at k
  exact le_of_add_le_add_left (eq.le.trans (add_le_add k le_rfl))

#print axioms marginal_lower
#print axioms marginal_upper
end Graviterra.General.Reach.Signal
end
