module
public import TetraStereo.Prune
public import TetraStereo.DelayEquality
@[expose] public section
/-!
# Graviterra · Simultaneous neighbor-prefix bounds on every finite graph
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/
noncomputable section
namespace Graviterra.Delay.Prefix
open Finset Replication.GraphMargin
open scoped Classical
universe u v
variable {I : Type u} [Fintype I] {J : Type v} [Fintype J]

theorem all_graphs (G : Graph I) : Assertion.{u,v} G :=
  universal_iff.mpr unrestricted_order_lower I G

theorem all_hits (G : Graph I) : HitLaw.{u,v} G :=
  (assertion_iff G).mp (all_graphs G)

def threshold (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (i : I) :=
  (r i : ℝ) + ∑ k ∈ univ.filter (fun k => 0 < G.q i k), -(∑ j ∈ P g k, g i j)

def LocalBudget (G : Graph I) (g : I → J → ℝ) (r t : I → ℕ) : Prop :=
  ∀ i, (∃ U ⊆ P g i, U.card = t i ∧ threshold G g r i < ∑ j ∈ U, g i j) ∧
    ∀ U ⊆ P g i, U.card < t i → ∑ j ∈ U, g i j ≤ threshold G g r i

theorem simultaneous (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (leg : Legal G g)
    (win : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    ∃ t : I → ℕ, LocalBudget G g r t ∧ Law G r (fun i => t i) := by
  obtain ⟨z,lz,up,pos,keep,zero,_,edge⟩ := prune leg
  have wz : ∀ i, (r i : ℝ) < ∑ j, z i j :=
    fun i => (win i).trans_le (sum_le_sum fun j _ => up i j)
  obtain ⟨F,hF,_,_,_⟩ := budget_exists lz wz
  refine ⟨fun i => F i univ,?_,all_graphs G J z r lz wz _ (hF univ)⟩
  have eq (k : I) : P z k = P g k := by ext j; simp [P,pos]
  have loss (i : I) : D z r i univ = threshold G g r i := by
    unfold D threshold
    rw [sum_filter]
    congr 1
    apply sum_congr rfl
    intro k _
    unfold debit
    rw [eq]
    by_cases same : i = k
    · subst k; simp [G.diag]
    rw [ite_eq_right same]
    by_cases e : 0 < G.q i k
    · rw [ite_eq_left e]
      congr 1
      exact sum_congr rfl fun j hj => edge i k j (mem_filter.mp hj).2 e
    rw [ite_eq_right e,neg_eq_zero]
    exact sum_eq_zero fun j hj => zero i k j same (mem_filter.mp hj).2 (Nat.eq_zero_of_not_pos e)
  intro i
  have total (U : Finset J) (h : U ⊆ P g i) :
      ∑ j ∈ U, z i j = ∑ j ∈ U, g i j :=
    sum_congr rfl fun j hj => keep i j (mem_filter.mp (h hj)).2
  obtain ⟨⟨U,hU,c,gt⟩,low⟩ := hF univ i
  rw [eq] at hU low
  rw [loss, total _ hU] at gt
  refine ⟨⟨U,hU,c,gt⟩,?_⟩
  intro V hV hsmall
  rw [←loss, ←total _ hV]
  exact low V hV hsmall

theorem arbitrary_word (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (leg : Legal G g)
    (w : J → ℕ) (win : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j : ℝ)) :
    ∃ t : I → ℕ, LocalBudget G (fun i (a : Σ j, Fin (w j)) => g i a.1) r t ∧
      Law G r (fun i => t i) := by
  let B := Σ j, Fin (w j)
  let z : I → B → ℝ := fun i j => g i j.1
  have legal : Legal G z := by
    refine ⟨fun i j => leg.cap _ _,fun i k j => leg.single i k j.1,?_⟩
    intro i k ne v len
    let y : J → ℕ := fun j => ∑ a, v ⟨j,a⟩
    have e : ∑ j, y j = ∑ b, v b := (Fintype.sum_sigma v).symm
    simpa only [B,z,y,Fintype.sum_sigma,Nat.cast_sum,mul_sum] using
      leg.block _ _ ne y (e.trans_le len)
  exact simultaneous G z r legal fun i => by
    simpa [B,z,Fintype.sum_sigma,mul_comm] using win i

theorem priced_neighbors (G : Graph I) (g : I → J → ℝ) (r : I → ℕ) (leg : Legal G g)
    (win : ∀ i, (r i : ℝ) < ∑ j, g i j) :
    ∃ t : I → ℕ, LocalBudget G g r t ∧ ∀ c : I → ℕ,
      ∃ f : I → ℕ, Function.Injective f ∧
        (∑ i, c i * loaded G r f i) ≤ ∑ i, c i * t i := by
  obtain ⟨t,h,law⟩ := simultaneous G g r leg win
  refine ⟨t,h,?_⟩
  intro c
  obtain ⟨f,inj,le⟩ := cheaper law c
  exact ⟨f,inj,by exact_mod_cast le⟩

end Graviterra.Delay.Prefix
