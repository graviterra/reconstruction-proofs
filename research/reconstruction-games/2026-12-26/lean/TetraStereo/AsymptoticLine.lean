module
public import TetraStereo.AsymptoticProject
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Poly
variable {K : IntermediateField ℚ ℝ} {X I J : Type}


def line (K : IntermediateField ℚ ℝ) : Forms K ℝ where
  Is f := ∃ a b : ℝ, a ∈ K ∧ b ∈ K ∧ ∀ t, f t = a + b*t
  const ha := ⟨_,0,ha,zero_mem _,by simp⟩
  add := by
    rintro f g ⟨a,b,ha,hb,ef⟩ ⟨c,d,hc,hd,eg⟩
    refine ⟨a+c,b+d,add_mem ha hc,add_mem hb hd,fun t => ?_⟩
    dsimp;rw [ef,eg];ring
  mul := by
    rintro f d hd ⟨a,b,ha,hb,e⟩
    refine ⟨d*a,d*b,mul_mem hd ha,mul_mem hd hb,fun t => ?_⟩
    dsimp;rw [e];ring

theorem line_id : (line K).Is (fun t => t) := ⟨0,1,zero_mem _,one_mem _,by simp⟩

theorem Test.closed {p} (h : Test (line K) p) : IsClosed {x | p x} := by
  induction h with
  | bot => simp
  | alt _ _ u v => exact u.union v
  | @block I _ f hf =>
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
    obtain ⟨a,b,_,_,e⟩ := hf i
    exact (funext e).symm ▸ (show Continuous (fun t => a+b*t) by fun_prop)

abbrev plane (K : IntermediateField ℚ ℝ) := extend (line K) Unit

def Lower (K : IntermediateField ℚ ℝ) (p : ℝ × (Unit → ℝ) → Prop) :=
  ∃ c D : ℝ, c ∈ K ∧ 0 ≤ c ∧ 0 ≤ D ∧ p (0,fun _ => c) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y : ℝ, 0 ≤ t → 0 ≤ y → p (t,fun _ => y) → c ≤ y+D*t

def Absent (p : ℝ × (Unit → ℝ) → Prop) :=
  ∀ᶠ t in 𝓝 (0:ℝ), ∀ y : ℝ, 0 ≤ t → 0 ≤ y → ¬ p (t,fun _ => y)

theorem one_block [Fintype I] (f : ℝ × (Unit → ℝ) → I → ℝ)
    (hf : ∀ i, (plane K).Is (fun x => f x i))
    (h : ∃ y : Unit → ℝ, (∀ j, 0 ≤ y j) ∧ ∀ i, f (0,y) i ≤ 0) :
    Lower K (fun x => ∀ i, f x i ≤ 0) := by
  have rep (i) : ∃ a b d : ℝ, a ∈ K ∧ d ∈ K ∧ ∀ t y : ℝ,
      f (t,fun _ => y) i = a + b*t - y*d := by
    obtain ⟨g,u,⟨a,b,ha,_,e⟩,hu,r⟩ := hf i
    refine ⟨a,b,-u (),ha,neg_mem (hu _),fun t y => ?_⟩
    simpa [e] using r (t,fun _ => y)
  choose a b d ha hd eq using rep
  obtain ⟨y,hy,hf'⟩ := h
  have hh (i) : a i ≤ y () * d i := by
    have q : f (0,fun _ => y ()) i ≤ 0 := hf' i
    simpa [eq,sub_nonpos] using q
  let T := univ.filter (fun i => 0 < a i)
  rcases T.eq_empty_or_nonempty with hem|hne
  · refine ⟨0,0,zero_mem _,le_rfl,le_rfl,fun i => ?_,Eventually.of_forall fun t y _ hy _ => ?_⟩
    · have le : a i ≤ 0 := le_of_not_gt fun pos => notMem_empty i
        (hem ▸ (show i ∈ T from mem_filter.mpr ⟨mem_univ _,pos⟩))
      simpa [eq] using le
    simpa using hy
  obtain ⟨j,hj,mx⟩ := T.exists_max_image (fun i => a i/d i) hne
  have pos (i) (hi : i ∈ T) : 0 < d i :=
    lt_of_not_ge fun le => (mem_filter.mp hi).2.not_ge ((hh i).trans
      (mul_nonpos_of_nonneg_of_nonpos (hy _) le))
  have dj := pos j hj
  have cj := div_pos (mem_filter.mp hj).2 dj
  refine ⟨_,|b j|/d j,div_mem (ha j) (hd j),cj.le,by positivity,fun i => ?_,
    Eventually.of_forall fun t z ht _ hz => ?_⟩
  · rw [eq,mul_zero,add_zero,sub_nonpos]
    rcases le_or_gt (d i) 0 with dn|dp
    · exact (hh i).trans (mul_le_mul_of_nonpos_right ((div_le_iff₀ dj).mpr (hh j)) dn)
    rcases le_or_gt (a i) 0 with an|ap
    · exact an.trans (mul_pos cj dp).le
    exact (div_le_iff₀ dp).mp (mx i (mem_filter.mpr ⟨mem_univ _,ap⟩))
  have l := hz j
  rw [eq] at l
  rw [div_le_iff₀ dj,add_mul,mul_right_comm,div_mul_cancel₀ _ dj.ne']
  linarith [mul_le_mul_of_nonneg_right (neg_le_abs (b j)) ht]


/-- Exact field-valued optimum at zero with a one-sided Lipschitz estimate,
or infeasibility throughout a one-sided neighborhood of zero. -/
theorem Test.lower {p} (h : Test (plane K) p) : Absent p ∨ Lower K p := by
  induction h with
  | bot => left;exact Eventually.of_forall fun _ _ _ _ => id
  | @block I ft f hf =>
    have hp := (Test.block (F:=plane K) f hf).elim.closed
    by_cases hz : ∃ y : Unit → ℝ, (∀ j, 0 ≤ y j) ∧ ∀ i, f (0,y) i ≤ 0
    · exact Or.inr (one_block f hf hz)
    left
    filter_upwards [hp.isOpen_compl.mem_nhds (show _ ∈ _ from hz)] with t ht
    exact fun y _ hy p => ht ⟨_,fun _ => hy,p⟩
  | @alt p q _ _ u v =>
    rcases u with u|⟨a,A,ka,ha,pa,ea,la⟩ <;> rcases v with v|⟨b,B,kb,hb,pb,eb,lb⟩
    · left;unfold Absent at *
      filter_upwards [u,v] with t ht hu
      exact fun y h hy => not_or_intro (ht _ h hy) (hu _ h hy)
    · right;refine ⟨b,B,kb,hb,pb,.inr eb,?_⟩
      unfold Absent at u;filter_upwards [u,lb] with t ht l
      exact fun y h hy e => l y h hy (e.resolve_left (ht y h hy))
    · right;refine ⟨a,A,ka,ha,pa,.inl ea,?_⟩
      unfold Absent at v;filter_upwards [v,la] with t ht l
      exact fun y h hy e => l y h hy (e.resolve_right (ht y h hy))
    right
    have k : min a b ∈ K ∧ (p (0,fun _ => min a b) ∨ q (0,fun _ => min a b)) := by
      rcases min_choice a b with h|h
      · rw [h];exact ⟨ka,.inl ea⟩
      rw [h];exact ⟨kb,.inr eb⟩
    refine ⟨_,max A B,k.1,le_min ha hb,pa.trans (le_max_left _ _),k.2,?_⟩
    filter_upwards [la,lb] with t h g
    rintro y ht hy (hp|hq)
    · exact (min_le_left a b).trans ((h y ht hy hp).trans (by gcongr;exact le_max_left _ _))
    exact (min_le_right a b).trans ((g y ht hy hq).trans (by gcongr;exact le_max_right _ _))

end Graviterra.Poly
