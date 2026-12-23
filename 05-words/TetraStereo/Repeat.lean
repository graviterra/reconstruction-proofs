module
public import TetraStereo.TreeBound
import TetraStereo.Replication.Graph

/-!
# Graviterra · Forest bounds for words with repeated probes
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

A subword is specified by multiplicities, including a possible zero count
for every probe. Counting the selected positions of each type preserves
both length and score. Conversely every subword can be realized by choosing
that many of the available positions of each type.
-/
noncomputable section
namespace Graviterra.Delay
open Finset
open scoped Classical
namespace Copies
variable {J : Type*} [Fintype J] (w : J → ℕ)

private def fiber (U : Finset (Σ j, Fin (w j))) (j : J) : Finset (Fin (w j)) :=
  univ.filter fun t => Sigma.mk j t ∈ U

private def counts (U : Finset (Σ j, Fin (w j))) (j : J) := (fiber w U j).card

private lemma length (U : Finset (Σ j, Fin (w j))) :
    U.card = ∑ j, counts w U j := by
  have eq : univ.filter (fun x => x ∈ U) = U := by ext; simp
  calc
    U.card = ∑ x, if x ∈ U then 1 else 0 := by rw [← sum_filter,eq]; simp
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      simp only [counts,fiber,card_eq_sum_ones,sum_filter]

private lemma score (U : Finset (Σ j, Fin (w j))) (a : J → ℝ) :
    (∑ x ∈ U, a x.1) = ∑ j, a j * (counts w U j : ℝ) := by
  have eq : univ.filter (fun x => x ∈ U) = U := by ext; simp
  calc
    _ = ∑ x, if x ∈ U then a x.1 else 0 := by rw [← sum_filter,eq]
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro j _
      change (∑ t : Fin (w j), if Sigma.mk j t ∈ U then a j else 0) = _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl

omit [Fintype J] in
private lemma mono {U V : Finset (Σ j, Fin (w j))} (sub : U ⊆ V) (j : J) :
    counts w U j ≤ counts w V j := by
  apply card_le_card
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp ht).2⟩

private lemma realize (V : Finset (Σ j, Fin (w j))) (u : J → ℕ)
    (le : ∀ j, u j ≤ counts w V j) : ∃ U ⊆ V, counts w U = u := by
  have choosePart (j) : ∃ T ⊆ fiber w V j, T.card = u j :=
    exists_subset_card_eq (le j)
  choose T inc size using choosePart
  let U := univ.filter fun x : Σ j, Fin (w j) => x.2 ∈ T x.1
  refine ⟨U,?_,?_⟩
  · intro x hx
    exact (mem_filter.mp (inc x.1 (mem_filter.mp hx).2)).2
  funext j
  have eq : fiber w U j = T j := by ext; simp [fiber,U]
  rw [counts,eq,size]

end Copies
open Copies

/-- Theorem 17 in multiplicity coordinates. V i is the positive subword of
row i, and M i is its shortest subword that beats the threshold together
with all losses from neighboring rows. -/
public theorem forest_word {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (q : I → I → ℕ) (r : I → ℕ) (g : I → J → ℝ) (w : J → ℕ)
    (symm : ∀ i j, q i j = q j i) (diag : ∀ i, q i i = 0)
    (forest : ∀ k i, 0 < q k i → ∃ c : I → Bool, c k = true ∧ c i = false ∧
      ∀ a b, 0 < q a b → c a = true → c b = false → a = k ∧ b = i)
    (cap : ∀ i j, g i j ≤ 1)
    (single : ∀ i k j, 0 < g i j → 0 < g k j → i = k)
    (block : ∀ i k, i ≠ k → ∀ v : J → ℕ, (∑ j, v j) ≤ q i k + 1 →
       (∑ j, g i j * (v j:ℝ)) ≤ 0 ∨ (∑ j, g k j * (v j:ℝ)) ≤ 0)
    (hw : ∀ i, (r i : ℝ) < ∑ j, g i j * (w j:ℝ)) :
    let V := fun i j => if 0 < g i j then w j else 0
    let N := fun i => ∑ j, V i j
    let B := fun i => univ.filter fun k => 0 < q i k
    let D := fun i => (r i : ℝ) + ∑ k ∈ B i, -(∑ j, g i j * (V k j:ℝ))
    ∃ M : I → ℕ, ∃ n : ℕ, ∃ P : (I → Fin n) → ℝ, ∃ f x : (I → Fin n) → I → ℕ,
      (∀ i, (∃ u : J → ℕ, (∀ j, u j ≤ V i j) ∧ (∑ j, u j) = M i ∧
          D i < ∑ j, g i j * (u j:ℝ)) ∧
        ∀ u : J → ℕ, (∀ j, u j ≤ V i j) → (∑ j, u j) < M i →
          (∑ j, g i j * (u j:ℝ)) ≤ D i) ∧
      (∀ a, 0 ≤ P a) ∧ (∑ a, P a = 1) ∧ (∀ a, Function.Injective (f a)) ∧
      (∀ a, P a ≠ 0 → ∀ i, x a i =
        (1 + r i) + ∑ k, if f a k < f a i then q k i * x a k else 0) ∧
      (∀ i, (∑ a, P a * x a i) ≤ M i ∧ M i ≤ N i) ∧
      ∀ c : I → ℕ, ∃ a, P a ≠ 0 ∧ (∑ i, c i * x a i) ≤ ∑ i, c i * N i := by
  intro V N B D
  let G : Replication.GraphMargin.Graph I := ⟨q,symm,diag⟩
  have leg : Replication.GraphMargin.Legal G g := ⟨cap,single,block⟩
  obtain ⟨expanded,_,_⟩ := Replication.GraphMargin.positions G g leg w
    (fun i => lt_of_le_of_lt (Nat.cast_nonneg _) (hw i))
  let h := fun i (a : Σ j, Fin (w j)) => g i a.1
  have win (i : I) : (r i:ℝ) < ∑ a, h i a := by
    simpa [h,Fintype.sum_sigma,mul_comm] using hw i
  let W := fun i => univ.filter fun a => 0 < h i a
  have same (i : I) : counts w (W i) = V i := by
    funext j
    by_cases p : 0 < g i j <;> simp [counts,fiber,W,h,V,p]
  have num (i : I) : (W i).card = N i := by rw [Copies.length w,same]
  have loss (i : I) : (r i:ℝ) + ∑ k ∈ B i, -(∑ a ∈ W k, h i a) = D i := by
    unfold D
    apply congrArg ((r i:ℝ) + ·)
    apply sum_congr rfl
    intro k _
    rw [show (∑ a ∈ W k, h i a) = _ from Copies.score w (W k) (g i),same]
  obtain ⟨M,n,P,f,x,minimum,np,mass,inj,law,room,priced⟩ :=
    forest_win q r h symm diag forest expanded.cap expanded.single
      (Replication.GraphMargin.prefix_block G h expanded) win
  refine ⟨M,n,P,f,x,?_,np,mass,inj,law,?_,?_⟩
  · intro i
    obtain ⟨⟨U,sub,card,beats⟩,small⟩ := minimum i
    constructor
    · refine ⟨counts w U,?_,(Copies.length w U).symm.trans card,?_⟩
      · intro j
        rw [← same i]
        exact Copies.mono w sub j
      rw [← loss i,← Copies.score w U (g i)]
      exact beats
    intro u le short
    obtain ⟨T,subT,eq⟩ := Copies.realize w (W i) u (by rw [same]; exact le)
    have fewer : T.card < M i := by rw [Copies.length w,eq]; exact short
    rw [← loss i,← eq,← Copies.score w T (g i)]
    exact small T subT fewer
  · exact fun i => ⟨(room i).1,(room i).2.trans_eq (num i)⟩
  intro c
  obtain ⟨a,live,cheap⟩ := priced c
  refine ⟨a,live,cheap.trans_eq ?_⟩
  exact sum_congr rfl fun i _ => congrArg (c i * ·) (num i)

#print axioms forest_word
end Graviterra.Delay
end
