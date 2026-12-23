module
public import TetraStereo.Gaussian.AbstractExperiment
public import TetraStereo.Gaussian.AbstractPrediction

/-!
# Graviterra · From quotient tests to fractional trajectory gains

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Each experiment comes with a finite-width path relation. Its initial
projection has rank at most the domain rank. The kernel of each
shortening step has rank at most the vertical rank. These local
requirements imply the global fractional inequality.
-/

@[expose] public section
noncomputable section
namespace Graviterra.General.Reach

variable {I : Type*} {W : Type} [Zero W] {X : W → W}

/-- The rank data for the paths of a quotient relation. The ranks r(k)
refer to prefixes of length k+1. -/
structure Paths (C : Columns W X) (F : I → Experiment) (width : I → ℕ) : Prop where
  lift : ∀ i n,
    ∃ (J : Type) (u : Fintype J), letI := u
      ∃ (H : Width (C.L n) (Word W n) J (C.view n))
      (P : Set (J → Word W n)) (r : ℕ → ℝ),
      Fintype.card J = width i ∧ H.old P ∧
      (F i).wins + (F i).N.r (F i).Z ≤ H.hits (C.L n).T P ∧
      r 0 ≤ (F i).N.r ((F i).P.map (F i).B ⊔ (F i).Z) ∧
      (∀ k ≤ n, r (k+1) ≤ r k + (F i).N.r (F i).Z) ∧
      r n = H.r P - H.hits (C.L n).K P ∧ r (n+1) = H.r P

/-- A unary observation is a prefix/suffix experiment. Its restriction
to the reachable part has the same coordinate maps. The observed ranks
on the two descriptions agree. -/
structure Unary (C : Columns W X) (F : I → Experiment) where
  u : ∀ n, (C.L n).X → ℝ
  start : ∀ p, u 0 p ≤ (C.L 0).mass p - (C.L 0).last p
  trim : ∀ n p, ∃ v, (C.L n).mass v ≤ (C.L (n+1)).mass p - (C.L (n+1)).last p ∧
    u (n+1) p ≤ u n v
  coordinates : ∀ n p, ∃ (i : I) (v : (C.L n).X),
    (C.L n).mass p = (F i).M.r (F i).P ∧
    (C.L n).hits p = (F i).score (F i).T ∧
    u n p = (F i).score (F i).U ∧
    (C.L n).last p = (F i).verticalRank ∧
    (C.L n).mass v = (F i).reachable ∧
    (C.L n).last v = (F i).M.r (part (F i).P (F i).B (F i).Z ⊓ (F i).B.ker) ∧
    u n v = (F i).M.r (success (part (F i).P (F i).B (F i).Z) (F i).B (F i).A (F i).U)

variable {C : Columns W X} {F : I → Experiment} {width : I → ℕ}

theorem Paths.forward (h : Paths C F width) (i : I) {q : ℝ} (hq : 1 ≤ q) :
    q * (F i).wins - (F i).budget ≤ width i * optimum C q := by
  obtain ⟨n,hl,hr⟩ := Ladder.length hq
  obtain ⟨J,u,H,P,r,card,hP,accept,init,step,short,full⟩ := h.lift i n
  have bound : ∀ k ≤ n+1, r k ≤ (F i).budget + ((k:ℝ)+1)*(F i).N.r (F i).Z := by
    intro k
    induction k with
    | zero =>
      intro _
      unfold Experiment.budget
      simp only [Nat.cast_zero]
      linarith only [init]
    | succ k ih =>
      intro hk
      rw [Nat.cast_succ]
      linarith only [ih (by omega),step k (by omega)]
  have best : H.gain n q P ≤ Fintype.card J * C.ladder.curve q :=
    (C.optimal_width n q hl hr _ H).2 ⟨P,hP,rfl⟩
  rw [card] at best
  apply le_trans _ best
  have left := bound n (Nat.le_succ _)
  have right := bound (n+1) le_rfl
  rw [short] at left
  rw [full,Nat.cast_succ] at right
  unfold Width.gain
  linarith only [mul_le_mul_of_nonneg_left accept (zero_le_one.trans hq),
    mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left right (sub_nonneg.mpr hl)]

lemma Experiment.restrict_vertical (d : Experiment) :
    part d.P d.B d.Z ⊓ d.B.ker = d.P ⊓ d.B.ker := by
  ext x
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨hp,hb⟩
  have e : d.B x = 0 := hb
  exact ⟨⟨hp,show d.B x ∈ d.Z by rw [e]; exact d.Z.zero_mem⟩,hb⟩

lemma Experiment.restrict_success (d : Experiment) :
    success (part d.P d.B d.Z) d.B d.A d.U = success d.P d.B d.A d.U := by
  ext x
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  intro hx
  refine ⟨⟨hx.1,d.avoids (d.B x) ?_⟩,hx.2⟩
  exact (d.compare d.U (.inr rfl)).1 _ |>.mpr (le_sup_left (a := (success d.P d.B d.A d.U).map d.B)
    (b := d.Z) ⟨x,hx,rfl⟩)

lemma Unary.bound (u : Unary C F) (n : ℕ) (p : (C.L n).X) :
    ((n:ℝ)+1)*u.u n p ≤ (C.L n).mass p - (C.L n).last p ∧
    ((n:ℝ)+2)*u.u n p ≤ (C.L n).mass p := by
  have a : ∀ n p, u.u n p ≤ (C.L n).last p := by
    intro k v
    obtain ⟨i,_,_,_,e,t,_⟩ := u.coordinates k v
    rw [e,t]
    exact (F i).free
  induction n with
  | zero =>
    simp only [Nat.cast_zero]
    constructor <;> linarith only [u.start p,a 0 p]
  | succ n ih =>
    obtain ⟨v,e,k⟩ := u.trim n p
    have l := mul_le_mul_of_nonneg_left k
      (show 0 ≤ (n:ℝ)+2 by positivity)
    rw [Nat.cast_succ]
    constructor <;> linarith only [l,e,(ih v).2,a (n+1) p]

lemma Unary.reverse (u : Unary C F) {q : ℝ} (hq : 1 ≤ q) (h : q * rate F ≤ 1) :
    optimum C q = 0 := by
  obtain ⟨n,hl,hr⟩ := Ladder.length hq
  obtain ⟨p,hp,_⟩ := C.ladder.optimum hl hr
  refine le_antisymm (hp.symm.trans_le ?_) (C.ladder.nonnegative q)
  obtain ⟨i,v,mass,hits,ref,last,small,terminal,free⟩ := u.coordinates n p
  rw [Experiment.restrict_success] at free
  rw [Experiment.restrict_vertical] at terminal
  have su : u.u n v = u.u n p := free.trans ref.symm
  have sv : (C.L n).last v = (C.L n).last p := terminal.trans last.symm
  obtain ⟨l,r⟩ := u.bound n v
  rw [su,sv,small] at l
  rw [su,small] at r
  have e : (C.L n).hits p = u.u n p + (F i).wins := by
    rw [hits,ref,(F i).increment]
  have f : q * (F i).wins ≤ (C.L n).mass p - (F i).reachable := by
    rw [mass,← (F i).cost]
    exact (dual F q (zero_lt_one.trans_le hq)).mp h i
  change (C.L n).gain n q p ≤ 0
  unfold Layer.gain
  rw [e]
  linarith only [f,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hl)]

#print axioms Paths.forward
#print axioms Unary.reverse
end Graviterra.General.Reach
end
