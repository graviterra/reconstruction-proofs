module
public import TetraStereo.InfiniteExtremes
/-! # Graviterra · Coefficient classification with actual no-marker closure realizations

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

omit [Fintype J] in
theorem inhabited (H : Profile P N univ p) (hp : p ≠ []) : Nonempty I := by
  by_contra he
  have : IsEmpty I := not_nonempty_iff.mp he
  have hc := (card H).1
  simp at hc
  cases p with
  | nil => contradiction
  | cons a p =>
    have ha := (card H).2 a (List.mem_cons_self ..)
    rw [List.sum_cons] at hc
    omega

def realized (d : ℕ) (c : ℝ) :=
  ∃ (D : Deck) (p : List ℕ) (C : Set (Option D.rows) → Set (Option D.rows)) (W : ℝ → ℕ),
    D.layers p ∧ p.length = d ∧ Implements C none some D.P D.N ∧ Digits.RealPrice D.P D.N W ∧
    Tendsto (fun r => (W r:ℝ)/r^(d-1)) atTop (𝓝 c)

variable {W : ℝ → ℕ} {c : ℝ} {r₀ q : ℕ}

theorem realize {D : Deck} (H : D.layers p) (hp : p.length = d) (hd : 0 < d)
    (hs : Rate.To (fun n => W n) (d-1) c)
    (hw : Digits.RealPrice D.P D.N W) : realized d c := by
  have : Nonempty D.cols := Deck.nonempty H (by rintro rfl;simp at hp;omega)
  obtain ⟨C,hc⟩ := no_markers D.P D.N D.dis D.anti D.bridge
  exact ⟨D,p,C,W,H,hp,hc,hw,Digits.interpolate hw hs⟩

theorem integer (hr : 0 < r₀) : realized 1 r₀ := by
  obtain ⟨D,h,hD⟩ := Tile.upper_sharp (p:=[r₀]) (by simpa [PositiveList] using hr)
  have := inhabited h (by simp)
  obtain ⟨W,hw⟩ := Digits.price_exists h D.dis
  refine realize h rfl zero_lt_one ?_ hw
  have e (l : ℕ) : W l = cap l [r₀] := by
    have E (T) := (hw _ (Nat.cast_nonneg l) T).symm.trans (hD l T)
    exact le_antisymm ((E _).mpr le_rfl) ((E _).mp le_rfl)
  simp [Rate.To,e,cap]

theorem explicit (hr : 0 < r₀) (hq : 0 < q) (hd : d = 0 → q ≤ r₀) :
    ∃ (D : Deck) (p : List ℕ) (C : Set (Option D.rows) → Set (Option D.rows)) (W : ℝ → ℕ),
      D.layers p ∧ p.length = d+2 ∧ Implements C none some D.P D.N ∧ Digits.RealPrice D.P D.N W ∧
      Tendsto (fun r => (W r:ℝ)/r^(d+1)) atTop (𝓝 (r₀/q:ℝ)) ∧
      (∀ l : ℕ, q ≤ l+1 → W l = formula r₀ q (l+1) d) ∧
      (Nat.Coprime q r₀ → let f := fun M : ℕ => W ((M-1:ℕ):ℝ); Period.has f q ∧ ∀ t, Period.has f t → q ∣ t) := by
  obtain ⟨D,p,hp,h,hD⟩ := spectrum hr hq d hd
  have : Nonempty D.cols := Deck.nonempty h (by rintro rfl;simp at hp)
  obtain ⟨C,hc⟩ := no_markers D.P D.N D.dis D.anti D.bridge
  have := inhabited h (by rintro rfl;simp at hp)
  obtain ⟨W,hw⟩ := Digits.price_exists h D.dis
  have e (l : ℕ) (hl : q ≤ l+1) : W l = formula r₀ q (l+1) d := by
    have E (T) := (hw _ (Nat.cast_nonneg l) T).symm.trans (hD l hl T)
    exact le_antisymm ((E _).mpr le_rfl) ((E _).mp le_rfl)
  refine ⟨D,p,C,W,h,hp,hc,hw,Digits.interpolate hw ?_,e,fun hcop => ?_⟩
  · apply (show Tendsto _ atTop _ from Rate.coeff (r:=r₀) hq d).congr'
    filter_upwards [eventually_ge_atTop q] with n hn
    rw [e n (by omega)]
  intro f
  have eq (n) (hn : q ≤ n) : f n = Period.actual r₀ q d n := by
    unfold f Period.actual;rw [e _ (by omega),Nat.sub_add_cancel (by omega)]
  obtain ⟨⟨_,P,N,hP⟩,least⟩ := Period.least (d:=d) hq hcop
  refine ⟨⟨hq,P,max N q,fun n hn => by rw [eq _ (by omega),hP n (by omega)]⟩,?_⟩
  rintro t ⟨ht,A,K,hA⟩
  exact least t ⟨ht,A,max K q,fun n hn => by rw [←eq _ (by omega),hA n (by omega)]⟩

theorem classification (hd : 0 < d) : realized d c ↔
    ∃ r q : ℕ, 0 < r ∧ 0 < q ∧ (d = 1 → q = 1) ∧ (d = 2 → q ≤ r) ∧ c = (r:ℝ)/q := by
  constructor
  · rintro ⟨D,p,C,W,H,rfl,_,hw,hl⟩
    by_cases he : p.length = 1
    · obtain ⟨m,rfl⟩ := List.length_eq_one_iff.mp he
      obtain ⟨h,v,g⟩ := grade H
      have := inhabited H (by simp)
      obtain ⟨n,hn,he',_⟩ := safe_eventual g D.dis hw
      refine ⟨n,1,hn,zero_lt_one,fun _ => rfl,fun e => by simp at e,?_⟩
      apply tendsto_nhds_unique hl
      apply tendsto_const_nhds.congr'
      filter_upwards [he'] with r hr
      simp [hr]
    have := inhabited H (by rintro rfl;simp at hd)
    obtain ⟨_,_,a,_,ha,_,_,lim⟩ := Digits.horizon H D.dis
    have eq := tendsto_nhds_unique hl (lim W hw)
    have h₁ := Rat.num_pos.mpr ha
    have h₂ : (a.num.natAbs:ℤ) = a.num := Int.natAbs_of_nonneg h₁.le
    have h₃ : 0 < a.den := a.den_pos
    have E : c = (a.num.natAbs:ℝ)/a.den := by
      rw [eq,Rat.cast_def,show (a.num:ℝ) = (a.num.natAbs:ℝ) by rw [←Int.cast_natCast,h₂]]
    refine ⟨a.num.natAbs,a.den,by omega,h₃,fun e => (he e).elim,fun e => ?_,E⟩
    have h₄ := (endpoints H D.dis e.ge hw hl).1
    rw [denominator,e,E] at h₄
    simp only [Nat.sub_self,List.take_zero,List.prod_nil,Nat.cast_one,div_one] at h₄
    exact Nat.cast_le.mp ((one_le_div (by positivity : 0 < (a.den:ℝ))).mp h₄)
  · rintro ⟨r,q,hr,hq,h₁,h₂,rfl⟩
    match d with
    | 0 => omega
    | 1 => rw [h₁ rfl,Nat.cast_one,div_one];exact integer hr
    | d+2 =>
      obtain ⟨D,p,C,W,h,hp,he,hw,hl,_⟩ := explicit (d:=d) hr hq (by intro e;apply h₂;omega)
      exact ⟨D,p,C,W,h,hp,he,hw,hl⟩

end Graviterra.Capped.Depth.Mixed
