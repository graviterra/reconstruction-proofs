module
public import TetraStereo.FramingCoarse
/-! # Graviterra · A fixed strict penalty on outside probes and the sharp upper bound

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {x : Word d} {g : Gaps d k} {μ : Idx k → ℤ} {e : ℕ} {u : Gaps e k}
variable {M C B : ℤ}

theorem penalty (hu : ∀ i, ∃ a, u a i < 0) (hp : ∀ a, 0 < μ a) :
    ∃ t, respects u t ∧ ∀ i, ∑ a, μ a*t a i < 0 := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun i => ∑ a, μ a*u a i).bddAbove
  let D := max C 0
  have hd : 0 ≤ D := le_max_right _ _
  refine ⟨outside u 1 D,outside_order u hd zero_lt_one,fun i => ?_⟩
  obtain ⟨a,ha⟩ := hu i
  let z := fun b => μ b*(if u b i < 0 then (D+1)*1 else 0)
  have hz (b) : 0 ≤ z b := by
    unfold z
    exact mul_nonneg (hp b).le (by split <;> omega)
  have hle : D+1 ≤ ∑ b, z b := by
    apply le_trans _ (single_le_sum (f:=z) (fun b _ => hz b) (mem_univ a))
    rw [show z a = μ a*(D+1) by simp [z,ha]]
    exact le_mul_of_one_le_left (by omega) (hp a)
  have hm : ∑ a, μ a*u a i ≤ D := le_trans (hC ⟨i,rfl⟩) (le_max_left ..)
  simp only [outside,mul_sub,sum_sub_distrib]
  exact sub_neg.mpr (hm.trans_lt (lt_of_lt_of_le (by omega) hle))

theorem kills (hc : centered g μ) (hp : ∀ a, 0 < μ a) (hu : ∀ i, ∑ a, μ a*u a i < 0)
    (w : Word d) (v : Word e) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ a, 0 ≤ score (g a) w + score (u a) v) : v = 0 := by
  have hh := sum_nonneg (s:=univ) fun a _ => mul_nonneg (hp a).le (h a)
  simp only [mul_add,sum_add_distrib,eval,hc _,zero_mul,sum_const_zero,zero_add] at hh
  have hn (i) := mul_nonpos_of_nonpos_of_nonneg (hu i).le (hv i)
  have hz := (sum_eq_zero_iff_of_nonpos fun i _ => hn i).mp
    (le_antisymm (sum_nonpos fun i _ => hn i) hh)
  exact funext fun i => (mul_eq_zero.mp (hz i (mem_univ _))).resolve_left (hu i).ne

def coeff (k : ℕ) : ℤ := ((k:ℤ)+2)+((k:ℤ)+1)

theorem height (hm : 0 < M) (hM : M^k ≤ C*B^(d-k)) (hkd : k ≤ d)
    (hb : 0 < B) (ha : ∀ a i, |g a i| ≤ M) (a i) :
    |adjust g (priorities k) B (k+1) a i|^k ≤ coeff k^k*C*B^d := by
  have hh := adjust_height ha hm.le hb a i
  have hk : ((k:ℤ)+1) ≤ ((k:ℤ)+1)*M := le_mul_of_one_le_right (by omega) hm
  have he : |adjust g (priorities k) B (k+1) a i| ≤ (coeff k*M)*B := by
    apply hh.trans
    exact mul_le_mul_of_nonneg_right (by unfold coeff;linarith) hb.le
  apply (pow_le_pow_left₀ (abs_nonneg _) he k).trans
  rw [mul_pow,mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (by unfold coeff;positivity : 0 ≤ coeff k^k)) (by positivity))
  rw [←mul_assoc, mul_assoc, ←pow_add,Nat.sub_add_cancel hkd]

theorem upper (he : EqTest g x) (hx : ∀ i, 0 < x i) (hk : 0 < k) (hkd : k ≤ d) :
    ∃ K : ℤ, 0 < K ∧ ∀ B, size x ≤ B → ∃ f, respects g f ∧ isolates f x B ∧
      (∀ w, valid B w → strict f w) ∧ ∀ a i, |f a i|^k ≤ K*B^d := by
  obtain ⟨μ,C,_,hC,h⟩ := coarse he hx hk hkd
  refine ⟨coeff k^k*C,by unfold coeff;positivity,fun B hB => ?_⟩
  have hb : 0 < B := lt_of_lt_of_le (sum_pos (fun i _ => hx i) univ_nonempty) hB
  obtain ⟨f,M,hf,_,hz,hm,hM,ha⟩ := h B hB
  have ht := priorities_pos (k:=k)
  exact ⟨_,hf.trans (respects_adjust _ ht hb),
    ⟨hx,hB,fun w hv => (priority ht (priorities_inj k) hv).2.trans (hz w hv)⟩,
    fun _ hv => (priority ht (priorities_inj k) hv).1,height hm hM hkd hb ha⟩

theorem external (he : EqTest g x) (hx : ∀ i, 0 < x i) (hk : 0 < k) (hkd : k ≤ d)
    (ho : ∀ i, ∃ a, u a i < 0) :
    ∃ K L : ℤ, 0 < K ∧ 0 < L ∧ ∀ B, size x ≤ B → ∃ (f : Gaps d k) (t : Gaps e k),
      respects g f ∧ respects u t ∧
      (∀ a i, |f a i|^k ≤ K*B^d) ∧ (∀ a i, |t a i| ≤ L*B) ∧
      ∀ (w : Word d) (v : Word e), (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ v i) →
        0 < size w + size v → size w + size v ≤ B →
        let F := fun a => score (f a) w + score (t a) v
        (∀ a, F a ≠ 0) ∧ Function.Injective F ∧
          ((∀ a, 0 < F a) ↔ ray x w ∧ v = 0) := by
  obtain ⟨μ,C,hp,hC,h⟩ := coarse he hx hk hkd
  obtain ⟨t,ht,ht'⟩ := penalty ho hp
  obtain ⟨A,hA,ha⟩ := table_bound t
  refine ⟨coeff k^k*C,((k:ℤ)+2)*A+((k:ℤ)+1),by unfold coeff;positivity,by positivity,
    fun B hB => ?_⟩
  have hb : 0 < B := lt_of_lt_of_le (sum_pos (fun i _ => hx i) univ_nonempty) hB
  obtain ⟨f,M,hf,hμ,hz,hm,hM,hf'⟩ := h B hB
  refine ⟨_,_,hf.trans (respects_adjust _ priorities_pos hb),
    ht.trans (respects_adjust _ priorities_pos hb),height hm hM hkd hb hf',
    adjust_height ha hA hb,fun w v hw hv hh hs => ?_⟩
  obtain ⟨hn,hi,h'⟩ := mixed_priority f t w v hh hs
  refine ⟨hn,hi,h'.trans ?_⟩
  by_cases e : v = 0
  · subst v
    simp only [size,Pi.zero_apply,sum_const_zero,add_zero] at hh hs
    simpa [score] using hz w ⟨hw,hh,hs⟩
  exact ⟨fun h' => (e (kills hμ hp ht' w v hv h')).elim,fun h' => (e h'.2).elim⟩

end Graviterra.Isolation.Framing
