module
public import TetraStereo.AsymptoticPlan
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

theorem SharpPlan.prepend (f : SharpPlan r 1 c) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℚ), 0 < a → 0 < b → a+b < 1 →
      0 < r*b-a → c*b+K*(r*b-a) ≤ 1 → ∀ (d : ℝ) (h : ℕ), SharpPlan r h d →
      0 < d → 0 < h → SharpPlan r (h+1) ((r*b-a)*c*d) := by
  obtain ⟨I,_,P,N,hp,⟨i,hi⟩,pf,qf,_,sl⟩ := f
  obtain ⟨K,kp,lo⟩ := sl rfl
  refine ⟨K,kp,?_⟩
  rintro a b ha hb hab hk bd d h ⟨J,_,R,S,hr,_,pg,qg,sg,_⟩ hd hh
  let U := fromBlocks P (of fun _ _ => a) 0 R
  let V := fromBlocks N (of fun _ _ => b) 0 S
  refine ⟨I ⊕ J,inferInstance,U,V,?_,⟨.inl i,?_⟩,?_⟩
  · rintro (u|u) (v|v)
    · exact hp u v
    · exact Or.inl ⟨ha,hb,hab⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact hr u v
  · rintro (v|v)
    · exact hi v
    · exact ha
  · have e : (fun δ => liftQ U - (r-δ) • liftQ V) =
        couple (r*b-a) b (fun δ => liftQ P - (r-δ) • liftQ N)
          (fun δ => liftQ R - (r-δ) • liftQ S) := by
      funext δ
      ext u v
      cases u <;> cases v <;> simp [couple,U,V]
      ring
    erw [e]
    exact ⟨Dual.couple pf pg hc hd hk hh b,
      Primal.couple qf qg hc hd hk hh (by exact_mod_cast hb.le),
      Spike.couple lo sg hc kp (by exact_mod_cast hb) hk bd,fun he => by omega⟩

theorem small_pair (hr : 0 < r) (hc : 0 < c) {u K : ℝ} (hu : 0 < u) (hk : 0 < K) :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ a+b < 1 ∧ 0 < r*b-a ∧ r*b-a < c ∧ u*b+K*(r*b-a) ≤ 1 := by
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (lt_min (show 0 < (1:ℝ)/(1+r) by positivity)
    (show 0 < 1/(u+K*r) by positivity))
  obtain ⟨hb',hk'⟩ := lt_min_iff.mp hb'
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (show max 0 (r*b-c) < r*b by
    exact max_lt (mul_pos hr hb) (sub_lt_self _ hc))
  obtain ⟨h0,h1⟩ := max_lt_iff.mp ha
  refine ⟨a,b,by exact_mod_cast h0,by exact_mod_cast hb,?_,by linarith,by linarith,?_⟩
  · have h : (a:ℝ)+b < 1 := by linarith [(lt_div_iff₀ (by positivity)).mp hb']
    exact_mod_cast h
  linarith [(lt_div_iff₀ (by positivity)).mp hk',mul_pos hk h0]

theorem sharp_plans (hr : 0 < r) (alg : IsAlgebraic ℚ r) (k : ℕ)
    (hc : 0 < c) (hc' : c ∈ ℚ⟮r⟯) (bound : k = 0 → 1+r < c) :
    SharpPlan r (k+1) c := by
  induction k generalizing c with
  | zero => exact simple_sharp hr alg (bound rfl) hc'
  | succ k ih =>
    let u := (1+r)+1
    have hu : 0 < u := by unfold u; positivity
    have ur : u ∈ ℚ⟮r⟯ := add_mem (add_mem (one_mem _)
      (IntermediateField.mem_adjoin_simple_self ℚ r)) (one_mem _)
    obtain ⟨K,kp,prepend⟩ := (simple_sharp hr alg (show 1+r < u by unfold u;linarith) ur).prepend hu
    obtain ⟨a,b,ha,hb,hab,hk,hk',bd⟩ := small_pair hr
      (show 0 < c/(u*(1+r)) by positivity) hu kp
    let κ := r*b-a
    let d := c/(κ*u)
    have hκ : 0 < κ := hk
    have hd : 0 < d := div_pos hc (mul_pos hκ hu)
    have hd' : 1+r < d := (lt_div_iff₀ (mul_pos hκ hu)).mpr (by
      unfold κ;linarith [(lt_div_iff₀ (by positivity)).mp hk'])
    have hm : κ ∈ ℚ⟮r⟯ := sub_mem
      (mul_mem (IntermediateField.mem_adjoin_simple_self ℚ r) (by simp)) (by simp)
    have g := ih hd (div_mem hc' (mul_mem hm ur)) (fun _ => hd')
    have eq : κ*u*d = c := mul_div_cancel₀ _ (mul_pos hκ hu).ne'
    rw [← eq]
    exact prepend a b ha hb hab hk bd d _ g hd (Nat.succ_pos k)



end Graviterra.Cost
