module
public import TetraStereo.SpectralTwoSharp

/-! # Graviterra. Linear cost from integer weak separation, including unused probes -/
@[expose] public section
namespace Graviterra.Isolation
open Finset
variable {d k : ℕ} {g f : Gaps d k} {x : Word d} {B : ℤ}

/-- The anchor is used. Other zero entries represent arbitrary unused probes. -/
structure WeakCertificate (g f : Gaps d k) (x : Word d) : Prop where
  nonneg (i) : 0 ≤ x i
  anchor : 0 < x none
  favorable (a) : ∃ i, 0 < x i ∧ 0 < g a i
  monotone (i a b) : ext g i a < ext g i b → ext f i a ≤ ext f i b
  feasible (a) : 0 ≤ score (f a) x
  active (z : Word d) : z none = 0 → (∀ i, x i = 0 → 0 ≤ z i) → z ≠ 0 →
    ∃ a, score (f a) x = 0 ∧ score (f a) z < 0

theorem WeakCertificate.strict_shift (h : WeakCertificate g f x) :
    ∃ p : Gaps d k, respects g p ∧ ∀ a, 0 < score (p a) x := by
  let C := (∑ a, |score (g a) x|)+1
  have hc : 0 < C := by
    have h' := sum_nonneg (s:=univ) (fun a _ => abs_nonneg (score (g a) x))
    unfold C; omega
  let p : Gaps d k := fun a i => g a i + if 0 < g a i then C else 0
  refine ⟨p,?_,?_⟩
  · intro i a b he
    have hp (a) : ext p i a = ext g i a + if 0 < ext g i a then C else 0 := by
      cases a with
      | none => simp [ext]
      | some _ => rfl
    rw [hp,hp]
    split_ifs <;> omega
  intro a
  obtain ⟨i,hi,he⟩ := h.favorable a
  have hu : |score (g a) x| < C := by
    unfold C
    have hh := (single_le_sum (f:=fun a => |score (g a) x|)
      (fun _ _ => abs_nonneg _) (mem_univ a))
    omega
  have hs : C ≤ ∑ j, (if 0 < g a j then C else 0)*x j := by
    refine le_trans ?_ (single_le_sum (a:=i)
      (fun j _ => mul_nonneg (by split <;> omega) (h.nonneg j)) (mem_univ _))
    rw [ite_eq_left he]
    exact le_mul_of_one_le_right hc.le (by omega)
  simp only [score,p,add_mul,sum_add_distrib]
  unfold score at hu
  linarith [(abs_lt.mp hu).1]

theorem WeakCertificate.off (h : WeakCertificate g f x) {w : Word d}
    (hw : valid B w) (hne : ¬ray x w) : ∃ a, score (f a) w < 0 := by
  let z : Word d := fun i => w i*x none - w none*x i
  have hn : z ≠ 0 := by
    intro he
    apply hne
    intro i
    exact sub_eq_zero.mp (congrFun he (some i))
  have hp (i) (hi : x i = 0) : 0 ≤ z i := by
    simp only [z,hi,mul_zero,sub_zero]
    exact mul_nonneg (hw.1 _) h.anchor.le
  obtain ⟨a,ha,hz⟩ := h.active z (sub_self _) hp hn
  have he : score (f a) z = score (f a) w*x none - w none*score (f a) x := by
    simp only [score,z,mul_sub,sum_sub_distrib,mul_sum,sum_mul]
    congr 1
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
  rw [he,ha,mul_zero,sub_zero] at hz
  exact ⟨a,by by_contra! ht; exact hz.not_ge (mul_nonneg ht h.anchor.le)⟩

theorem onray_score {w : Word d} (hw : valid B w) (hx : 0 < x none) (hr : ray x w) (u : Word d) :
    0 < w none ∧ score u w*x none = w none*score u x := by
  have he (i) : w i*x none = w none*x i := by
    cases i
    · rfl
    · exact hr _
  constructor
  · by_contra! hn
    have hz := (hn.antisymm (hw.1 _))
    have hu (i) : w i = 0 := (mul_eq_zero.mp
      (show w i*x none = 0 by rw [he,hz,zero_mul])).resolve_right hx.ne'
    have hp := hw.2.1
    simp [size,hu] at hp
  · rw [score,score,sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_assoc,he,mul_left_comm]

theorem WeakCertificate.linear (h : WeakCertificate g f x) :
    ∃ K : ℤ, ∀ B : ℤ, 0 < B → ∃ u : Gaps d k,
      respects g u ∧ (∀ w, valid B w → (win u w ↔ ray x w)) ∧
      ∀ a i, |u a i| ≤ K*B := by
  obtain ⟨p,ho,hp⟩ := h.strict_shift
  obtain ⟨C,hc,hC⟩ := table_bound p
  obtain ⟨D,hd,hD⟩ := table_bound f
  refine ⟨(C+1)*D+C,fun B hb => ?_⟩
  let L := (C+1)*B
  have hl : 0 < L := by unfold L; positivity
  let u : Gaps d k := fun a i => L*f a i+p a i
  have he (w : Word d) (a) : score (u a) w = L*score (f a) w + score (p a) w := by
    simp only [score,u,add_mul,sum_add_distrib,mul_assoc,mul_sum]
  refine ⟨u,?_,?_,?_⟩
  · intro i a b hu
    have hadd (a) : ext u i a = L*ext f i a + ext p i a := by cases a <;> simp [ext,u]
    rw [hadd,hadd]
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h.monotone i a b hu) hl.le)
      (ho i a b hu)
  · intro w hw
    constructor
    · intro hh
      by_contra hn
      obtain ⟨a,ha⟩ := h.off hw hn
      have hs : score (p a) w ≤ C*B := by
        apply le_trans _ (mul_le_mul_of_nonneg_left hw.2.2 hc)
        rw [size,mul_sum]
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (abs_le.mp (hC _ _)).2 (hw.1 _)
      have ht := hh a
      rw [he] at ht
      have hle := mul_le_mul_of_nonneg_left (by omega : score (f a) w ≤ -1) hl.le
      unfold L at ht hle
      linarith
    intro hr a
    have hs : 0 < score (u a) x := by
      rw [he]; exact add_pos_of_nonneg_of_pos (mul_nonneg hl.le (h.feasible _)) (hp _)
    obtain ⟨hv,hu⟩ := onray_score hw h.anchor hr (u a)
    exact pos_of_mul_pos_left (hu.symm ▸ mul_pos hv hs) h.anchor.le
  · intro a i
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_pos hl]
    have ht := mul_le_mul_of_nonneg_left (hD a i) hl.le
    unfold L at ht ⊢
    nlinarith [hC a i,show 1 ≤ B by omega]

end Graviterra.Isolation
