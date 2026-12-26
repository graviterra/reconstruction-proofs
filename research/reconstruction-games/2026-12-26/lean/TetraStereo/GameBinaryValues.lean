module
public import TetraStereo.GameWords

@[expose] public section
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
noncomputable section
open Module Matrix Finset Filter Topology

namespace Graviterra.Absorption
open scoped Classical
open Game
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]

omit [Nonempty I] in
theorem binary_implement (α : ℝ) (D Q : Matrix I I ℚ) (x y : I → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (h : ∀ i j, 0 < D i j ∧ D i j < Q i j)
    (hr : liftQ D *ᵥ y = α • (liftQ Q *ᵥ y)) (hl : x ᵥ* liftQ D = α • (x ᵥ* liftQ Q)) :
    ∃ b : ℕ, 0 < b ∧ ∃ G : Game (I × Fin b) (I × Fin b),
      (∀ i j, G.reward i j = 0 ∨ G.reward i j = 1) ∧ G.Equalizers α := by
  obtain ⟨d,b,P,N,_,hb,H⟩ := integer_blocks D Q h
  let : NeZero b := ⟨hb.ne'⟩
  let G := coded b P N
  have eq (i j) (l : Fin b) :
      (∑ k, G.gap α (i,k) (j,l)) =
        (d:ℝ) * (liftQ D i j - α * liftQ Q i j) := by
    obtain ⟨_,hp,hb',he,he'⟩ := H i j
    unfold G
    rw [block_coded P N α i j l hp hb',he,he']
    simp;ring
  have e (i j) (k l : Fin b) : G.gap α (i,k) (j,l) = G.gap α (i,l) (j,k) := by
    simp [G,gap,coded,add_comm]
  have pos (i j) := lt_trans (H i j).1 (H i j).2.1
  refine ⟨b,hb,G,fun i j => by simp only [G,coded];split <;> simp,
    fun i => x i.1,fun j => y j.1,⟨fun i => hx _,?_,?_⟩,⟨fun j => hy _,?_,?_⟩⟩
  · rintro ⟨j,l⟩
    exact ⟨(j,-l),by simp [G,coded,(pos _ _).ne']⟩
  · rintro ⟨j,l⟩
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,eq]
    have he : (∑ i, x i * liftQ D i j) = α * ∑ i, x i * liftQ Q i j := congrFun hl j
    rw [← mul_zero (d:ℝ),← sub_eq_zero.mpr he,mul_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · rintro ⟨i,k⟩
    exact ⟨(i,-k),by simp [G,coded,(pos _ _).ne']⟩
  · rintro ⟨i,k⟩
    rw [Fintype.sum_prod_type]
    have hh (j) : (∑ l, G.gap α (i,k) (j,l)) =
        (d:ℝ) * (liftQ D i j - α * liftQ Q i j) :=
      (sum_congr rfl fun l _ => e i j k l).trans (eq i j k)
    simp only [← mul_sum,hh]
    have he : (∑ j, liftQ D i j * y j) = α * ∑ j, liftQ Q i j * y j := congrFun hr i
    rw [← mul_zero (d:ℝ),← sub_eq_zero.mpr he,mul_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun j _ => by ring

def BinaryRealized (α : ℝ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (_ : Nonempty T) (G : Game T T),
    (∀ i j, G.reward i j = 0 ∨ G.reward i j = 1) ∧
    G.Equalizers α ∧ G.Uniform α ∧ G.Discounted α ∧ G.Limit α ∧ G.StrongValue α

private theorem end_value (r : ℚ) (h : r = 0 ∨ r = 1) : BinaryRealized r := by
  let G : Game (Fin 1) (Fin 1) := ⟨fun _ _ => False,fun _ _ => r⟩
  have e : G.Equalizers r :=
    ⟨fun _ => 1,fun _ => 1,by simp [rowEqual,gap,G],by simp [colEqual,gap,G]⟩
  have s := strong e
  exact ⟨Fin 1,inferInstance,inferInstance,G,fun _ _ => h,e,s.uniform,s.discounted,has_limit s,s⟩

theorem binary_values (α : ℝ) (lo : 0 ≤ α) (hi : α ≤ 1) :
    IsAlgebraic ℚ α ↔ BinaryRealized α := by
  constructor
  · intro h
    rcases lo.eq_or_lt with e|ha
    · rw [← e];simpa using end_value 0 (.inl rfl)
    rcases hi.eq_or_lt with e|hb
    · rw [e];simpa using end_value 1 (.inr rfl)
    obtain ⟨n,_,hn,T,v,w,hv,hw,he,hs⟩ := algebraic_model α h
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨B,x,y,hx,hy,hr,hl⟩ := balance α T v w hv hw he hs
    obtain ⟨D,Q,z,hz,hp,h₁,h₂,_⟩ := positive_pencil α ha hb B x y hx hy hr hl
    obtain ⟨b,hb',G,hG,hE⟩ := binary_implement α D Q x z hx hz hp h₁ h₂
    let : Nonempty (Fin b) := ⟨⟨0,hb'⟩⟩
    have s := strong hE
    exact ⟨Fin n × Fin b,inferInstance,inferInstance,G,hG,hE,s.uniform,s.discounted,has_limit s,s⟩
  · rintro ⟨T,f,n,G,_,_,_,_,H,_⟩
    exact algebraic_limit H
end Graviterra.Absorption

