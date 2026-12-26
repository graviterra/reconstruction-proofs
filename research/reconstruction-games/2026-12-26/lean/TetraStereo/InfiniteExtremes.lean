module
public import TetraStereo.InfiniteRatios
/-! # Graviterra · Attainment of both coefficient endpoints at fixed profile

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

def denominator (p : List ℕ) := (p.take (p.length-2)).prod

theorem denom_pos (hp : PositiveList p) : 0 < denominator p := by
  unfold denominator
  exact List.prod_pos fun a ha => hp a (List.mem_of_mem_take ha)

theorem cheap_sequence (hp : PositiveList p) (hn : 2 ≤ p.length) :
    ∃ x : ℕ → ℕ, (∀ l, ∃ y, Allowed l p (x l) y) ∧
      Rate.To x (p.length-1) (1/denominator p) := by
  induction p with
  | nil => simp at hn
  | cons m p ih =>
    have hm := hp m (List.mem_cons_self ..)
    have hp' : PositiveList p := fun a ha => hp a (List.mem_cons_of_mem _ ha)
    by_cases h : 2 ≤ p.length
    · obtain ⟨Y,hy,hl⟩ := ih hp' h
      let Z := fun n => Y n ⌈/⌉ m
      refine ⟨fun n => Y n + (1+(n*Z n + Z n)),fun l => ?_,?_⟩
      · obtain ⟨z,hz⟩ := hy l
        have hZ : Y l ≤ m*Z l := (ceilDiv_le_iff_le_mul hm).mp le_rfl
        exact ⟨Y l,by dsimp;omega,z,Z l,hz,by omega,by rw [Nat.add_mul,one_mul];dsimp;omega⟩
      have he : denominator (m::p) = m*denominator p := by
        unfold denominator
        rw [List.length_cons,show p.length+1-2 = p.length-2+1 by omega,List.take_succ_cons,
          List.prod_cons]
      have hs := Rate.ceil hl (by omega) hm
      have e := Rate.add (Rate.shift hl) (Rate.add (Rate.fixed 1 (Nat.succ_pos (p.length-1)))
        (Rate.add (Rate.times hs) (Rate.shift hs)))
      rw [he,Nat.cast_mul,mul_comm (m:ℝ),←div_div,List.length_cons,
        show (p.length+1)-1 = p.length-1+1 by omega]
      simpa only [zero_add,add_zero] using e
    cases p with
    | nil => simp at hn
    | cons a p =>
      have e : p = [] := by cases p <;> simp_all
      subst p
      have ha := hp' a (List.mem_cons_self ..)
      refine ⟨fun n => n+2,fun l => ?_,?_⟩
      · exact ⟨1,by dsimp;omega,0,1,⟨by omega,0,0,rfl,by simp,by simp⟩,by omega,by simp;omega⟩
      · simpa [denominator] using Rate.add Rate.lin (Rate.fixed 2 zero_lt_one)

variable {W : ℝ → ℕ} {c : ℝ}

theorem endpoints (H : Profile P N univ p) (hd : ∀ j, Disjoint (P j) (N j))
    (hn : 2 ≤ p.length) (hw : Digits.RealPrice P N W)
    (lim : Tendsto (fun r => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 c)) :
    1/(denominator p:ℝ) ≤ c ∧ c ≤ (p.prod:ℝ) := by
  have hm : p ≠ [] := by rintro rfl;simp at hn
  have : Nonempty I := by
    have hcard := (card H).1
    by_contra he
    have : IsEmpty I := not_nonempty_iff.mp he
    simp at hcard
    cases p with
    | nil => contradiction
    | cons a p =>
      have hp := (card H).2 a (List.mem_cons_self ..)
      rw [List.sum_cons] at hcard
      omega
  obtain ⟨h,v,g⟩ := grade H
  obtain ⟨y,hy,e⟩ := attain g hd hw lim
  have ht := level_bound g hy (show p.length-2 ≤ p.length by omega)
  rw [show p.length-(p.length-2) = 2 by omega,e] at ht
  have hp : 0 < (denominator p:ℝ) := by exact_mod_cast denom_pos (card H).2
  refine ⟨(div_le_iff₀' hp).mpr ((penultimate g hy H hn).trans ht),?_⟩
  apply le_of_tendsto_of_tendsto (lim.comp tendsto_natCast_atTop_atTop) (Rate.upper p hm)
  exact Eventually.of_forall fun l =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((hw _ (Nat.cast_nonneg l) _).mp (bounds H hd l).1)) (by positivity)

theorem cheap_endpoint {G : Option I → Set I}
    (H : Profile G Cheap.harm univ p) (hd : ∀ j, Disjoint (G j) (Cheap.harm j))
    (hn : 2 ≤ p.length) (hs : Cheap.sharp G p)
    (hw : Digits.RealPrice G Cheap.harm W)
    (lim : Tendsto (fun r => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 c)) :
    c = 1/(denominator p:ℝ) := by
  apply le_antisymm _ (endpoints H hd hn hw lim).1
  obtain ⟨x,hx,h⟩ := cheap_sequence (card H).2 hn
  apply le_of_tendsto_of_tendsto (lim.comp tendsto_natCast_atTop_atTop) h
  refine Eventually.of_forall fun l => ?_
  obtain ⟨y,hy⟩ := hx l
  obtain ⟨z,hz,hz',h₁⟩ := hs l (x l) y hy
  have e : W l ≤ x l := (hw _ (Nat.cast_nonneg l) _).mp
    ⟨z,by rw [Fintype.sum_option,hz',hz],fun i _ => h₁ i⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr e) (by positivity)

theorem dear_endpoint {D : Deck} (hs : ∀ l, D.price l (cap l p)) (hn : p ≠ [])
    (hw : Digits.RealPrice D.P D.N W)
    (lim : Tendsto (fun r => (W r:ℝ)/r^(p.length-1)) atTop (𝓝 c)) :
    c = (p.prod:ℝ) := by
  have eq (l : ℕ) : W l = cap l p := by
    have he (T) := (hw _ (Nat.cast_nonneg l) T).symm.trans (hs l T)
    exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
  exact tendsto_nhds_unique (lim.comp tendsto_natCast_atTop_atTop)
    ((show Tendsto _ atTop _ from Rate.upper p hn).congr'
      (Eventually.of_forall fun l => by simp [eq]))

end Graviterra.Capped.Depth.Mixed
