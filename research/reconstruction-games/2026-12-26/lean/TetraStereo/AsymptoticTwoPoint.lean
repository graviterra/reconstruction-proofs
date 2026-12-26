module
public import TetraStereo.AsymptoticOffset
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Module Finset Matrix Filter Topology
open scoped Classical IntermediateField
namespace Graviterra.Cost
open Transfer Absorption
variable {I J : Type} [Fintype I] [Fintype J]
variable {r c μ δ η s : ℝ} {n h d : ℕ}

variable {A L : Matrix I I ℝ} {x y z : I → ℝ} {B ε : ℝ}

def naturalVec (n : I → ℕ) (i : I) : ℝ := n i

def Cheap (F : ℝ → Matrix I I ℝ) (h : ℕ) (c ε δ : ℝ) :=
  ∃ p : I → ℕ, Achieves (F δ) 1 (naturalVec p) ∧ δ^h * volume (naturalVec p) ≤ c+ε

theorem diff_pair {u v : I → ℝ} (a : ℝ) (i : I)
    (left : |(A *ᵥ u) i + a - 1| ≤ B) (right : |(A *ᵥ v) i + a - 1| ≤ B) :
    |(A *ᵥ (v-u)) i| ≤ 2*B := by
  rw [mulVec_sub,Pi.sub_apply]
  obtain ⟨h,g⟩ := abs_le.mp left
  obtain ⟨l,r⟩ := abs_le.mp right
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- At either of two explicitly related probe thresholds a near-cheap
integer solution is impossible. No interval packing argument is required. -/
theorem Law.two_point [Nonempty I] {K : IntermediateField ℚ ℝ}
    (H : Law A L x y s) (hs : 0 < s) (lin : LinearIndependent ℚ y)
    (sp : Submodule.span ℚ (Set.range y) = K.toSubalgebra.toSubmodule)
    (card : Fintype.card I = d+1) (hd : 0 < d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ η : ℝ, 0 < η → η ≤ ρ →
      ¬ (Cheap (fun δ => A+δ • L) 1 s⁻¹ (ρ*η) (η^(d+1)) ∧
        Cheap (fun δ => A+δ • L) 1 s⁻¹ (ρ*η) (η^(d+1)/(1+η))) := by
  obtain ⟨D,dl,st⟩ := H.stable hs
  obtain ⟨C,cp,tr⟩ := H.transverse
  obtain ⟨g,gp,space⟩ := spacing H.yp lin sp
  have dp := one_pos.trans_le dl
  obtain ⟨ρ,hp,hu,a,b,w⟩ := tune (inv_pos.mpr hs) dp cp gp
  refine ⟨ρ,hp,?_⟩
  rintro η ep el ⟨⟨m,wm,bm⟩,⟨n,wn,bn⟩⟩
  rw [pow_one] at bm bn
  let δ := η^(d+1)
  let u := naturalVec m
  let v := naturalVec n
  have hδ : 0 < δ := by unfold δ;positivity
  have eu := el.trans hu
  have et : ρ*η ≤ 1 := (mul_le_of_le_one_left ep.le hu).trans eu
  have d1 : δ ≤ ρ*η := by
    unfold δ;rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one ep.le eu hd).trans
      (by simpa using el)) ep.le
  have d2 : δ/(1+η) ≤ ρ*η :=
    (div_le_self hδ.le (by linarith : (1:ℝ) ≤ 1+η)).trans d1
  obtain ⟨lm,em⟩ := st δ _ u hδ d1 et wm bm
  obtain ⟨ln,en⟩ := st _ _ v (by positivity) d2 et wn bn
  rw [←mul_assoc] at lm ln
  obtain ⟨ne,le⟩ := different hδ ep eu a lm ln
  let p : I → ℤ := fun j => (n j:ℤ) - (m j:ℤ)
  have eq (j) : (p j:ℝ) = (v-u) j := by simp [p,v,u,naturalVec]
  have q : volume (v-u) = volume v-volume u := by simp [volume,sum_sub_distrib]
  have nz : p ≠ 0 := by
    intro zero
    have same : v-u = 0 := funext fun i => by rw [←eq,zero];simp
    rw [same] at q
    have zero' : volume (0 : I → ℝ) = 0 := by simp [volume]
    exact ne.ne (zero'.symm.trans q)
  have e := tr (v-u) _ (by positivity : 0 ≤ 2*(D*(ρ*η))) fun i =>
    diff_pair _ i (em i) (en i)
  let α := C*(2*(D*ρ))
  have ap : 0 < α := by unfold α;positivity
  have near (i) : |(p i:ℝ)-(volume v-volume u)*y i| ≤ α*η := by
    rw [eq,←q,show α*η = C*(2*(D*(ρ*η))) by unfold α;ring]
    exact e i
  refine obstruct_spacing (x:=p) hd ep eu gp (by positivity) ap b w (fun T ht ht' => ?_)
    ne le (fun i => ?_)
  · have lower := space p nz _ _ _ ht (mul_pos ap ep).le ht' near
    rwa [card,Nat.add_sub_cancel] at lower
  have yl := (single_le_sum (fun j _ => (H.yp j).le) (mem_univ i)).trans H.sy.le
  have yq := mul_le_of_le_one_right ne.le yl
  have y0 := mul_nonneg ne.le (H.yp i).le
  obtain ⟨l,r⟩ := abs_le.mp (near i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩


end Graviterra.Cost
