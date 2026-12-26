module
public import TetraStereo.SpectralTwoCover

/-! # Graviterra. Linear support cost and quadratic total cost for every irredundant cover -/
@[expose] public section
namespace Graviterra.Isolation
open Finset
variable {d e k : ℕ} {g : Gaps d k} {u : Gaps e k} {x : Word d} {B C : ℤ}

theorem mixed_priority (g : Gaps d k) (u : Gaps e k) (w : Word d) (v : Word e)
    (h : 0 < size w + size v) (hB : size w + size v ≤ B) :
    let f := fun a => score (adjust g (priorities k) B (k+1) a) w +
      score (adjust u (priorities k) B (k+1) a) v
    (∀ a, f a ≠ 0) ∧ Function.Injective f ∧
      ((∀ a, 0 < f a) ↔ ∀ a, 0 ≤ score (g a) w + score (u a) v) := by
  let q := (k:ℤ)+1
  let p := priorities k
  let t := size w+size v
  let c := fun a => score (g a) w + score (u a) v
  let f := fun a => score (adjust g p B q a) w + score (adjust u p B q a) v
  have he (a) : f a = (q*B+1)*c a+p a*t := by unfold f c t; rw [adjust_eval,adjust_eval];ring
  have hp (a) : 0 < p a ∧ p a ≤ q := priorities_pos a
  have hn (a) : 0 < p a*t := mul_pos (hp a).1 h
  have hu (a) : p a*t ≤ q*B := mul_le_mul (hp a).2 hB h.le ((hp a).1.le.trans (hp a).2)
  have hh (a) := priority_sign (u:=c a) (hn a) (hu a)
  have hlt (a b) (hab : c a < c b) : f a < f b := by
    rw [he,he]
    have ht := hn b
    have hb := hu b
    have hm : 0 ≤ q*B+1 := by omega
    nlinarith [hu a,mul_le_mul_of_nonneg_left (show c a+1 ≤ c b by omega) hm]
  change (∀ a, f a ≠ 0) ∧ Function.Injective f ∧ ((∀ a, 0 < f a) ↔ ∀ a, 0 ≤ c a)
  refine ⟨fun a => ?_,fun a b e => ?_,forall_congr' fun a => ?_⟩
  · rw [he];have := hh a;omega
  · rcases lt_trichotomy (c a) (c b) with ht|ht|ht
    · exact False.elim ((hlt a b ht).ne e)
    · rw [he,he,ht,add_right_inj] at e
      exact priorities_inj k (mul_right_cancel₀ h.ne' e)
    · exact False.elim ((hlt b a ht).ne e.symm)
  · rw [he];exact (hh a).1

def outside (u : Gaps e k) (B C : ℤ) : Gaps e k :=
  fun a i => u a i - (if u a i < 0 then (C+1)*B else 0)

theorem outside_order (u : Gaps e k) (hc : 0 ≤ C) (hb : 0 < B) :
    respects u (outside u B C) := by
  intro i a b h
  have he (a) : ext (outside u B C) i a =
      ext u i a - (if ext u i a < 0 then (C+1)*B else 0) := by
    cases a with
    | none => simp [ext]
    | some _ => rfl
  rw [he,he]
  have hh := mul_pos (by omega : 0 < C+1) hb
  split_ifs <;> omega

theorem outside_kills (ho : ∀ i, ∃ a, u a i < 0)
    (hc : 0 ≤ C) (hg : ∀ a i, |g a i| ≤ C) (hu : ∀ a i, |u a i| ≤ C)
    (w : Word d) (v : Word e) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hn : v ≠ 0) (hb : 0 < B) (hs : size w + size v ≤ B) :
    ∃ a, score (g a) w + score (outside u B C a) v < 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  change v i ≠ 0 at hi
  obtain ⟨a,ha⟩ := ho i
  have hw' : score (g a) w ≤ C*size w := by
    rw [score,size,mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (abs_le.mp (hg _ _)).2 (hw _)
  have hv' : score (u a) v ≤ C*size v := by
    rw [score,size,mul_sum]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (abs_le.mp (hu _ _)).2 (hv _)
  have ht : (C+1)*B ≤ score (u a) v - score (outside u B C a) v := by
    simp only [score,outside,sub_mul,sum_sub_distrib,sub_sub_cancel]
    refine le_trans ?_ (single_le_sum (a:=i)
      (fun j _ => mul_nonneg (by split <;> positivity) (hv j)) (mem_univ _))
    rw [ite_eq_left ha]
    exact le_mul_of_one_le_right (by positivity) (by have := hv i; omega)
  exact ⟨a,by nlinarith⟩

theorem table_bound (g : Gaps d k) : ∃ C : ℤ, 0 ≤ C ∧ ∀ a i, |g a i| ≤ C := by
  let v (p : Option (Fin k) × Option (Fin d)) := |g p.1 p.2|
  obtain ⟨p,_,hp⟩ := exists_max_image univ v univ_nonempty
  exact ⟨v p,abs_nonneg _, fun a i => hp (a,i) (mem_univ _)⟩

theorem adjust_height (hg : ∀ a i, |g a i| ≤ C) (hc : 0 ≤ C) (hb : 0 < B) (a i) :
    |adjust g (priorities k) B (k+1) a i| ≤ (((k:ℤ)+2)*C+((k:ℤ)+1))*B := by
  rw [adjust]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by positivity : 0 < ((k:ℤ)+1)*B+1),
    abs_of_pos (priorities_pos a).1]
  have hu := mul_le_mul_of_nonneg_left (hg a i) (show 0 ≤ ((k:ℤ)+1)*B+1 by positivity)
  nlinarith [(priorities_pos a).2,show 1 ≤ B by omega]

theorem cover_support (hg : Cover g) (hd : 0 < d) (hx : ∀ i, 0 < x i) :
    ∃ K : ℤ, ∀ B, size x ≤ B → ∃ f : Gaps d k, respects g f ∧ isolates f x B ∧
      (∀ w, valid B w → strict f w) ∧ ∀ a i, |f a i| ≤ K*B := by
  obtain ⟨u,hu,he⟩ := hg.ray_table hd hx
  obtain ⟨C,hc,hm⟩ := table_bound u
  refine ⟨((k:ℤ)+2)*C+((k:ℤ)+1),fun B hB => ?_⟩
  have hb : 0 < B := lt_of_lt_of_le (sum_pos (fun i _ => hx i) univ_nonempty) hB
  refine ⟨adjust u (priorities k) B (k+1),hu.trans (respects_adjust _ priorities_pos hb),
    ⟨hx,hB,fun w hw => ?_⟩,fun w hw => (priority priorities_pos (priorities_inj k) hw).1,
    adjust_height hm hc hb⟩
  exact (priority priorities_pos (priorities_inj k) hw).2.trans (he _ hw.1)


theorem cover_external (hg : Cover g) (hd : 0 < d) (hx : ∀ i, 0 < x i)
    (ho : ∀ i, ∃ a, u a i < 0) :
    ∃ K L : ℤ, ∀ B, size x ≤ B → ∃ (f : Gaps d k) (t : Gaps e k),
      respects g f ∧ respects u t ∧
      (∀ a i, |f a i| ≤ K*B) ∧ (∀ a i, |t a i| ≤ L*B^2) ∧
      ∀ (w : Word d) (v : Word e), (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ v i) →
        0 < size w + size v → size w + size v ≤ B →
        let F := fun a => score (f a) w + score (t a) v
        (∀ a, F a ≠ 0) ∧ Function.Injective F ∧
          ((∀ a, 0 < F a) ↔ ray x w ∧ v = 0) := by
  obtain ⟨y,hy,he⟩ := hg.ray_table hd hx
  obtain ⟨A,ha,hA⟩ := table_bound y
  obtain ⟨D,hd',hD⟩ := table_bound u
  let C := A+D
  have hc : 0 ≤ C := by unfold C;omega
  have h1 (a i) : |y a i| ≤ C := (hA _ _).trans (by unfold C;omega)
  have h2 (a i) : |u a i| ≤ C := (hD _ _).trans (by unfold C;omega)
  let q := (k:ℤ)+1
  have hq : 0 < q := by unfold q;omega
  refine ⟨(q+1)*C+q,(q+1)*(2*C+1)+q,fun B hB => ?_⟩
  have hb : 0 < B := lt_of_lt_of_le (sum_pos (fun i _ => hx i) univ_nonempty) hB
  let t := outside u B C
  have hu : respects u t := outside_order u hc hb
  have ht (a i) : |t a i| ≤ (2*C+1)*B := by
    have := abs_le.mp (h2 a i)
    unfold t outside
    rw [abs_le]
    split <;> constructor <;> nlinarith [show 1 ≤ B by omega]
  refine ⟨adjust y (priorities k) B q,adjust t (priorities k) B q,
    hy.trans (respects_adjust _ priorities_pos hb),hu.trans (respects_adjust _ priorities_pos hb),
    adjust_height h1 hc hb,?_,?_⟩
  · intro a i
    apply (adjust_height ht (by positivity) hb a i).trans
    unfold q
    have hp : (k:ℤ)+1 ≤ ((k:ℤ)+1)*B := le_mul_of_one_le_right (by positivity) (by omega)
    linarith [mul_le_mul_of_nonneg_right hp hb.le]
  · intro w v hw hv hh hs
    obtain ⟨hn,hi,hm⟩ := mixed_priority y t w v hh hs
    refine ⟨hn,hi,hm.trans ?_⟩
    by_cases h : v = 0
    · simpa [score,h] using he w hw
    obtain ⟨a,ha⟩ := outside_kills ho hc h1 h2 w v hw hv h hb hs
    exact ⟨fun h' => False.elim (ha.not_ge (h' a)),fun h' => False.elim (h h'.2)⟩

end Graviterra.Isolation
