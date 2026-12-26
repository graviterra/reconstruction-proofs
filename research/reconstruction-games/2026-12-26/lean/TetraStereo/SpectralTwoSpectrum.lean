module
public import TetraStereo.SpectralTwoExamples
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod

/-! # Graviterra. A fixed strict profile of cost Θ(B^((k+l)/k)) for every k ≥ 1, l ≥ 0 -/
@[expose] public section
namespace Graviterra.Isolation
open Finset
variable {d k l H : ℕ} {B : ℤ} {x : Word d} {g : Gaps d k}

theorem price_scaled (h : isolates g x B) (hg : bounded g H) (hd : 0 < d)
    (hB : size x + d ≤ B) :
    B^d ≤ (size x+d)^d * (2*(d:ℤ)+1)^k * (H:ℤ)^k ∧
    B < 2*(size x+d)*H := by
  let K := size x+d
  have hx : 0 < size x := sum_pos (fun i _ => h.pos i) univ_nonempty
  have hp : 0 < K := by unfold K; omega
  let R := (B/K).toNat
  have hu : 1 ≤ B/K := (Int.le_ediv_iff_mul_le hp).mpr (by rw [one_mul];exact hB)
  have he : (R:ℤ) = B/K := by unfold R;omega
  have hr : 0 < R := by omega
  have hb : (R:ℤ)*K ≤ B := (Int.le_ediv_iff_mul_le hp).mp he.le
  have hb' : B < ((R:ℤ)+1)*K := (Int.ediv_lt_iff_lt_mul hp).mp (by omega)
  have hcost : 0 < H := hr.trans_le (linear h hg hd hr hb)
  have h1 : ((R:ℤ)+1)^d ≤ (2*(d:ℤ)*H+1)^k := by exact_mod_cast price h hg hr hb
  have h2 : (2*(d:ℤ)*H+1)^k ≤ ((2*(d:ℤ)+1)*H)^k :=
    pow_le_pow_left₀ (by positivity) (by linarith [show (1:ℤ) ≤ H by omega]) _
  constructor
  · have hide : size x+d = K := rfl
    rw [hide]
    apply (pow_le_pow_left₀ (by omega : 0 ≤ B) hb'.le d).trans
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (h1.trans h2) (pow_nonneg hp.le _)).trans
      (le_of_eq (by rw [mul_pow];ring))
  · have h3 := linear h hg hd hr hb
    have h4 : (R:ℤ)+1 ≤ 2*H := by omega
    exact hb'.trans_le ((mul_le_mul_of_nonneg_right h4 hp.le).trans (le_of_eq (by unfold K;ring)))

theorem bound_exists {C : ℤ} (h : ∀ a i, |g a i|^k ≤ C) :
    ∃ H : ℕ, bounded g H ∧ (H:ℤ)^k ≤ C := by
  let v (p : Option (Fin k) × Option (Fin d)) := |g p.1 p.2|
  obtain ⟨p,_,hp⟩ := exists_max_image univ v univ_nonempty
  have he : ((v p).toNat:ℤ) = v p := Int.toNat_of_nonneg (abs_nonneg _)
  exact ⟨(v p).toNat,fun a i => by rw [he];exact hp (a,i) (mem_univ _),
    by rw [he];exact h p.1 p.2⟩

theorem bounded.scores (h : bounded g H) :
    ∃ S : Option (Option (Fin k)) → Word d,
      (∀ a i, 0 ≤ S a i ∧ S a i ≤ (2:ℤ)*H) ∧
      ∀ a i, S none i - S (some a) i = g a i := by
  refine ⟨fun a i => H-ext g i a,?_,?_⟩
  · rintro (_|a) i
    · simp only [ext];omega
    · have he := abs_le.mp (h a i)
      simp only [ext]; omega
  · intro a i; simp [ext]

theorem Frame.square {x : Word k} {g : Gaps k k} {z : Fin 0 → Word k}
    {H W : ℤ} (h : Frame x g z (fun _ => 1) H W) (hB : size x ≤ B) :
    ∃ u : Gaps k k, respects g u ∧ isolates u x B ∧
      (∀ w, valid B w → strict u w) ∧
      ∀ a i, |u a i|^k ≤ (((k:ℤ)+2)*H + ((k:ℤ)+1))^k * B^k := by
  let q := (k:ℤ)+1
  have hp := priorities_pos (k:=k)
  have hb : 0 < B := lt_of_lt_of_le (sum_pos (fun i _ => h.xpos i) univ_nonempty) hB
  refine ⟨adjust g (priorities k) B q,respects_adjust _ hp hb,
    ⟨h.xpos,hB,fun w hw => ?_⟩,fun w hw => (priority hp (priorities_inj k) hw).1,?_⟩
  · rw [(priority hp (priorities_inj k) hw).2,←h.kernel]
    have he : score (g none) w + ∑ j, score (g (some j)) w = 0 := by
      unfold score
      rw [sum_comm (s:=univ) (t:=univ),←sum_add_distrib]
      apply sum_eq_zero
      intro i _
      have hx := h.balance i
      simp only [one_mul] at hx
      rw [←sum_mul,←add_mul,hx,zero_mul]
    constructor
    · intro hm
      have ht : (∑ j, score (g (some j)) w) = 0 :=
        le_antisymm (by linarith [hm none]) (sum_nonneg fun j _ => hm (some j))
      exact ⟨fun j => (sum_eq_zero_iff_of_nonneg fun i _ => hm (some i)).mp ht j (mem_univ _),
        fun j => j.elim0⟩
    · rintro ⟨hh,_⟩ (_|j)
      · simp [hh] at he; exact he.ge
      · exact (hh j).ge
  · intro a i
    rw [←mul_pow]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [adjust]
    apply (abs_add_le _ _).trans
    have hq : 0 < q := by unfold q; omega
    rw [abs_mul,abs_of_pos (by positivity : 0 < q*B+1),abs_of_pos (hp a).1]
    have hu := mul_le_mul_of_nonneg_left (h.upper a i) (show 0 ≤ q*B+1 by positivity)
    unfold q at hu ⊢
    nlinarith [(hp a).2,h.hpos,show 1 ≤ B by omega]

theorem rational_exponents {k l : ℕ} {x : Word (k+l)} (hk : 0 < k) (hx : ∀ i, 0 < x i) :
    (∀ j, Function.Injective (ext (baseG k l x) j)) ∧
    ∃ C : ℤ, ∀ B : ℤ, size x ≤ B →
      ∃ (u : Gaps (k+l) k) (H : ℕ),
        respects (baseG k l x) u ∧ isolates u x B ∧ (∀ w, valid B w → strict u w) ∧
        bounded u H ∧ (H:ℤ)^k ≤ C * B^(k+l) := by
  refine ⟨base_strict hk hx,?_⟩
  obtain ⟨H,h⟩ := base_frame hk hx
  cases l with
  | zero =>
    refine ⟨(((k:ℤ)+2)*H + ((k:ℤ)+1))^k,fun B hb => ?_⟩
    obtain ⟨u,ho,hi,hs,hu⟩ := h.square hb
    obtain ⟨M,hm,he⟩ := bound_exists hu
    exact ⟨u,M,ho,hi,hs,hm,he⟩
  | succ l =>
    refine ⟨priceConstant k (l+1) H 1,fun B hb => ?_⟩
    obtain ⟨u,ho,hi,hs,hu⟩ := h.upper_price (Nat.succ_pos _) hb
    obtain ⟨M,hm,he⟩ := bound_exists hu
    exact ⟨u,M,ho,hi,hs,hm,he⟩

end Graviterra.Isolation
