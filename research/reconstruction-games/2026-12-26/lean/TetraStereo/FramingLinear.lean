module
public import TetraStereo.FramingPrivate
/-! # Graviterra · Linear total range when selected private rivals cover all outsiders

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset Matrix Filter Topology
open scoped Classical
namespace Graviterra.Isolation.Framing
variable {d k l : ℕ}

variable {x : Word d} {g : Gaps d k} {e : ℕ} {u : Gaps e k}

theorem scaled (hx : ∀ i, 0 < x i) (hb : Balanced g (fun _ => 1)) :
    ∃ m : Word d, (∀ i, 0 < m i) ∧ ∀ w : Word d, (∀ i, 0 ≤ w i) →
      ((∀ a, 0 ≤ score (fun i => g a i*m i) w) ↔ ray x w) := by
  let P := ∏ i, x i
  have hp : 0 < P := prod_pos fun i _ => hx i
  have hm (i) : ∃ v : ℤ, x i * v = P := by
    obtain ⟨v,hv⟩ := dvd_prod_of_mem x (mem_univ i)
    exact ⟨v,hv.symm⟩
  choose m hmul using hm
  have hpos (i) : 0 < m i := pos_of_mul_pos_right ((hmul i).symm ▸ hp) (hx i).le
  refine ⟨m,hpos,fun w hw => ?_⟩
  · let v : Word d := fun i => m i*w i
    have hv (i) : 0 ≤ v i := mul_nonneg (hpos _).le (hw _)
    have he (a) : score (fun i => g a i*m i) w = score (g a) v := by simp only [score,v,mul_assoc]
    have eq (i : Fin d) : v (some i) = v none ↔ w (some i)*x none = w none*x (some i) := by
      have hf (j) : x j * v j = P * w j := by unfold v;rw [←mul_assoc,hmul]
      constructor
      · intro h
        apply mul_left_cancel₀ hp.ne'
        linear_combination (x (some i)*x none)*h + x (some i)*hf none - x none*hf (some i)
      · intro h
        apply mul_left_cancel₀ (mul_pos (hx (some i)) (hx none)).ne'
        linear_combination x none*hf (some i) - x (some i)*hf none + P*h
    simp only [he]
    rw [hb.units v hv]
    exact ⟨fun h i => (eq i).mp (h _),fun h i => by
      cases i with
      | none => rfl
      | some i => exact (eq i).mpr (h i)⟩


theorem private_linear (hx : ∀ i, 0 < x i) (hb : Balanced g (fun _ => 1))
    {p : Idx d → Idx k} (hp : chosen g p) (hu : ∀ j, ∃ i, u (p i) j < 0) :
    ∃ K L : ℤ, ∀ B, size x ≤ B → ∃ (f : Gaps d k) (t : Gaps e k),
      respects g f ∧ respects u t ∧
      (∀ a i, |f a i| ≤ K*B) ∧ (∀ a i, |t a i| ≤ L*B) ∧
      ∀ (w : Word d) (v : Word e), (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ v i) →
        0 < size w + size v → size w + size v ≤ B →
        let F := fun a => score (f a) w + score (t a) v
        (∀ a, F a ≠ 0) ∧ Function.Injective F ∧
          ((∀ a, 0 < F a) ↔ ray x w ∧ v = 0) := by
  obtain ⟨m,hm,he⟩ := scaled hx hb
  let y : Gaps d k := fun a i => g a i*m i
  have ho : respects g y := by
    intro i a b hab
    have he (a) : ext y i a = ext g i a * m i := by cases a <;> simp [ext,y]
    rw [he,he]
    exact mul_lt_mul_of_pos_right hab (hm _)
  obtain ⟨μ,hμ,hz⟩ := left hp
  have hz' (j) : drift p μ y j = 0 := by
    simp only [drift,y,Int.cast_mul,←mul_assoc,←sum_mul,hz,zero_mul]
  obtain ⟨t,ht,ht'⟩ := outside_private hu hμ
  obtain ⟨C,hC,hc⟩ := table_bound y
  obtain ⟨D,hD,hd⟩ := table_bound t
  refine ⟨((k:ℤ)+2)*C+((k:ℤ)+1),((k:ℤ)+2)*D+((k:ℤ)+1),fun B hB => ?_⟩
  have hb : 0 < B := lt_of_lt_of_le (sum_pos (fun i _ => hx i) univ_nonempty) hB
  refine ⟨_,_,ho.trans (respects_adjust _ priorities_pos hb),
    ht.trans (respects_adjust _ priorities_pos hb),adjust_height hc hC hb,
    adjust_height hd hD hb,fun w v hw hv hh hs => ?_⟩
  obtain ⟨hn,hi,h'⟩ := mixed_priority y t w v hh hs
  refine ⟨hn,hi,h'.trans ?_⟩
  by_cases e : v = 0
  · simpa [score,e,y] using he w hw
  exact ⟨fun h' => (e (flow_kills hμ hz' ht' w v hv h')).elim,fun h' => (e h'.2).elim⟩

theorem selected (hg : Cover g) (hd : 0 < d) :
    ∃ (f : Gaps d k) (p : Idx d → Idx k), respects g f ∧ Balanced f (fun _ => 1) ∧ chosen f p := by
  obtain ⟨f,hf,he⟩ := hg.balanced_ones hd
  choose p hp using he.own
  exact ⟨f,p,hf,he,hp⟩

end Graviterra.Isolation.Framing
