module
public import TetraStereo.SpectralTwoFrame
public import Mathlib.Data.Nat.Find

/-! # Graviterra. A finite power bound for prescribed integer equilibrium data -/
@[expose] public section
namespace Graviterra.Isolation
open Finset

variable {d k l : ℕ} {B b H W q : ℤ} {x : Word d}
variable {g : Gaps d k} {z : Fin l → Word d} {μ : Option (Fin k) → ℤ}

def ext (g : Gaps d k) (i : Option (Fin d)) : Option (Option (Fin k)) → ℤ
  | none => 0
  | some a => g a i

def respects (g u : Gaps d k) := ∀ i a c, ext g i a < ext g i c → ext u i a < ext u i c

theorem respects.trans {f u : Gaps d k} (h : respects f g) (h' : respects g u) :
    respects f u := fun i a c he => h' i a c (h i a c he)

theorem respects_error {u : Gaps d k} {M D : ℤ}
    (hd : 0 ≤ D) (hm : 2*D < M) (hf : ∀ a i, |u a i - M*g a i| ≤ D) : respects g u := by
  have he (i) (a) : |ext u i a - M*ext g i a| ≤ D := by
    cases a
    · simpa [ext] using hd
    · exact hf _ _
  intro i a c hl
  have hh : ext g i a+1 ≤ ext g i c := by omega
  linarith [(abs_le.mp (he i a)).2,(abs_le.mp (he i c)).1,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ M by omega)]

theorem respects_adjust (g : Gaps d k) {p : Option (Fin k) → ℤ}
    (hp : ∀ a, 0 < p a ∧ p a ≤ q) (hb : 0 < B) : respects g (adjust g p B q) := by
  have hq := (hp none).1.trans_le (hp none).2
  have he (i) (a) :
      0 ≤ ext (adjust g p B q) i a - (q*B+1)*ext g i a ∧
      ext (adjust g p B q) i a - (q*B+1)*ext g i a ≤ q := by
    cases a with
    | none => simp [ext,hq.le]
    | some a => simp [ext,adjust,(hp a).1.le,(hp a).2]
  intro i a c hl
  have hh : ext g i a+1 ≤ ext g i c := by omega
  have hm : q < q*B+1 := by nlinarith [show 1 ≤ B by omega]
  linarith [(he i a).2,(he i c).1,mul_le_mul_of_nonneg_left hh (show 0 ≤ q*B+1 by omega)]

def priorities (k : ℕ) : Option (Fin k) → ℤ
  | none => 1
  | some i => i.val + 2

theorem priorities_pos (a : Option (Fin k)) :
    0 < priorities k a ∧ priorities k a ≤ (k:ℤ)+1 := by
  cases a <;> simp only [priorities] <;> omega

theorem priorities_inj (k : ℕ) : Function.Injective (priorities k) := by
  rintro (_|a) (_|b) h <;> simp [priorities] at h ⊢ <;> omega

theorem base_exists (hk : 0 < k) (hH : 0 < H) (hb : 0 < B) {C : ℤ} (hc : 0 ≤ C) :
    ∃ b : ℤ, C < b ∧ H*B < b^k ∧ b^k ≤ (C+2)^k * H * B := by
  have ht := mul_pos hH hb
  have hh : ∃ n : ℕ, H*B < (n:ℤ)^k :=
    ⟨(H*B).toNat+1,lt_of_lt_of_le (by omega)
      (le_self_pow₀ (by omega) hk.ne')⟩
  let n := Nat.find hh
  have hn : H*B < (n:ℤ)^k := Nat.find_spec hh
  have ha : 1 < n := by
    by_contra! hle
    have h' := pow_le_pow_left₀ (Int.natCast_nonneg n) (show (n:ℤ) ≤ 1 by omega) k
    rw [one_pow] at h'
    omega
  have hu : ((n:ℤ)-1)^k ≤ H*B := by
    have h' := not_lt.mp (Nat.find_min hh (m:=n-1) (by change n-1 < n;omega))
    rwa [Int.natCast_sub (by omega : 1 ≤ n),Int.natCast_one] at h'
  refine ⟨C+n,by omega,hn.trans_le (pow_le_pow_left₀ (by omega) (by omega) k),?_⟩
  calc
    _ ≤ ((C+2)*((n:ℤ)-1))^k := pow_le_pow_left₀ (by omega)
      (by nlinarith [show (2:ℤ) ≤ n by omega]) _
    _ = (C+2)^k * ((n:ℤ)-1)^k := mul_pow _ _ _
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (by positivity)

theorem Frame.bound (h : Frame x g z μ H W) (hb : 0 < b) (hl : 0 < l)
    (hc : 2*err k l H W < b) :
    respects g (weighted b g z μ) ∧
    ∀ a i, |weighted b g z μ a i| ≤ (W*H + err k l H W)*b^l := by
  have hH := h.hpos
  have hw := (h.pos none).trans_le (h.cap none)
  have herr : 0 ≤ err k l H W := by unfold err; positivity
  constructor
  · apply respects_error (by positivity) _ (h.error hb hl)
    calc
      _ = 2*err k l H W*b^(l-1) := by ring
      _ < b*b^(l-1) := mul_lt_mul_of_pos_right hc (by positivity)
      _ = b^l := by rw [←pow_succ', Nat.sub_add_cancel hl]
      _ ≤ b^l*μ none := le_mul_of_one_le_right (by positivity) (by have := h.pos none;omega)
  intro a i
  have hu := h.error hb hl a i
  have hv : |(b^l*μ none)*g a i| ≤ b^l*W*H := by
    rw [abs_mul,abs_of_pos (mul_pos (by positivity) (h.pos none))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h.cap _) (by positivity))
      (h.upper _ _) (abs_nonneg _) (by positivity)
  have hs := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show 1 ≤ b by omega) (show l-1 ≤ l by omega)) herr
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hu, abs_le.mp hv]

def priceConstant (k l : ℕ) (H W : ℤ) :=
  let q := (k:ℤ)+1
  let D := err k l H W
  ((q+1)*(W*H+D)+q)^k * ((2*D+2)^k*H)^l

theorem Frame.upper_price (h : Frame x g z μ H W) (hl : 0 < l) (hB : size x ≤ B) :
    ∃ u : Gaps d k, respects g u ∧ isolates u x B ∧
      (∀ w, valid B w → strict u w) ∧
      ∀ a i, |u a i|^k ≤ priceConstant k l H W * B^(k+l) := by
  let D := err k l H W
  let q := (k:ℤ)+1
  have hH := h.hpos
  have hw := (h.pos none).trans_le (h.cap none)
  have hD : 0 ≤ D := by unfold D err; positivity
  have hq : 0 < q := by unfold q;omega
  have hb : 0 < B := lt_of_lt_of_le (sum_pos (fun i _ => h.xpos i) univ_nonempty) hB
  obtain ⟨b,hc,hx',hb'⟩ := base_exists h.kpos hH hb (C:=2*D) (by omega)
  have hp : 0 < b := by omega
  obtain ⟨ho,hbound⟩ := h.bound hp hl hc
  let f := weighted b g z μ
  have ht := priorities_pos (k:=k)
  refine ⟨adjust f (priorities k) B q,ho.trans (respects_adjust _ ht hb),
    ⟨h.xpos,hB,fun w hv => ?_⟩,fun w hv => (priority ht (priorities_inj k) hv).1,?_⟩
  · exact (priority ht (priorities_inj k) hv).2.trans (h.zero hp hx' hv)
  intro a i
  let K := ((q+1)*(W*H+D)+q)
  have hs : |adjust f (priorities k) B q a i| ≤ K*B*b^l := by
    rw [adjust]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos (by positivity : 0 < q*B+1),abs_of_pos (ht a).1]
    have hl' := one_le_pow₀ (show 1 ≤ b by omega) (n:=l)
    have hq' : q ≤ q*B*b^l := by
      have h1 := le_mul_of_one_le_right hq.le (show 1 ≤ B by omega)
      exact h1.trans (le_mul_of_one_le_right (by positivity) hl')
    have hle : (q*B+1)*|f a i| ≤ ((q+1)*B) * ((W*H+D)*b^l) :=
      mul_le_mul (by linarith [show 1 ≤ B by omega]) (hbound a i) (abs_nonneg _) (by positivity)
    have ht' : priorities k a ≤ q := (ht a).2
    unfold K
    linarith
  apply (pow_le_pow_left₀ (abs_nonneg _) hs k).trans
  have hK : 0 ≤ K := by unfold K; positivity
  rw [mul_pow,mul_pow,←pow_mul,Nat.mul_comm l k,pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb' l)
    (show 0 ≤ K^k*B^k by positivity))
  change _ ≤ (K^k*((2*D+2)^k*H)^l)*B^(k+l)
  rw [pow_add,mul_pow _ B l]
  exact le_of_eq (by ring)

end Graviterra.Isolation
