module
public import TetraStereo.InfiniteCluster
/-! # Graviterra · Compactness of optimal words and attainment

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth.Mixed
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {d m n : ℕ} {S : Finset I} {h : I → ℕ} {v : J → ℕ}

variable [Fintype I] [Fintype J] {r : ℝ} {x : J → ℕ} {y : J → ℝ}

variable [Nonempty I] {W : ℝ → ℕ} {c : ℝ} {a : ℕ → ℝ} {X : ℕ → J → ℕ}

structure Sequence (P N : J → Set I) (W : ℝ → ℕ) (a : ℕ → ℝ) (X : ℕ → J → ℕ) : Prop where
  large : Tendsto a atTop atTop
  win : ∀ᶠ n in atTop, wins P N (a n) (X n)
  cost : ∀ᶠ n in atTop, ∑ j, X n j = W (a n)

theorem accumulation (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (lim : Tendsto (fun r => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 c))
    (hs : Sequence P N W a X) (hy : Tendsto (fun n => scaled v (a n) (X n)) atTop (𝓝 y)) :
    Program P N h v y ∧ charge v p.length 0 y = c := by
  refine ⟨cluster g hd hs.large hs.win hy,tendsto_nhds_unique (cost_limit g hs.large hy) ?_⟩
  apply (lim.comp hs.large).congr'
  filter_upwards [hs.cost] with n hn
  simp only [Function.comp_apply,hn]

theorem compact (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (lim : Tendsto (fun r => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 c))
    (hs : Sequence P N W a X) :
    ∃ (φ : ℕ → ℕ) (y : J → ℝ), StrictMono φ ∧
      Tendsto (fun n => scaled v (a (φ n)) (X (φ n))) atTop (𝓝 y) ∧
      Program P N h v y ∧ charge v p.length 0 y = c := by
  let M := (Fintype.card J+1:ℝ)^p.length*(c+1)
  have hh : ∀ᶠ n in atTop, scaled v (a n) (X n) ∈ Set.Icc 0 (fun _ => M) := by
    filter_upwards [hs.win,hs.cost,hs.large.eventually (eventually_gt_atTop 0),
      (lim.comp hs.large).eventually_lt_const (show c < c+1 by linarith)] with n hn he hr ht
    refine ⟨fun j => by change 0 ≤ scaled v (a n) (X n) j;unfold scaled;positivity,fun j => ?_⟩
    apply (box g hd hr hn j).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [←fee g hr,fee_norm g hr,←Nat.cast_sum,he]
    exact ht.le
  obtain ⟨y,_,φ,hφ,hy⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
  have hs' : Sequence P N W (a ∘ φ) (X ∘ φ) :=
    ⟨hs.large.comp hφ.tendsto_atTop,hφ.tendsto_atTop.eventually hs.win,
      hφ.tendsto_atTop.eventually hs.cost⟩
  exact ⟨φ,y,hφ,hy,accumulation g hd lim hs' hy⟩

theorem attain (g : Graded P N univ p h v) (hd : ∀ j, Disjoint (P j) (N j))
    (hw : Digits.RealPrice P N W)
    (lim : Tendsto (fun r => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 c)) :
    ∃ y, Program P N h v y ∧ charge v p.length 0 y = c := by
  choose X hX he using fun n => optimum hw (Nat.cast_nonneg n)
  have hs : Sequence P N W Nat.cast X :=
    ⟨tendsto_natCast_atTop_atTop,Eventually.of_forall hX,Eventually.of_forall he⟩
  obtain ⟨_,y,_,_,hh⟩ := compact g hd lim hs
  exact ⟨y,hh⟩

end Graviterra.Capped.Depth.Mixed
