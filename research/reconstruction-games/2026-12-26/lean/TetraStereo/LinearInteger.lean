module
public import TetraStereo.LinearStable
/-! Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI). -/
@[expose] public noncomputable section
open Finset Matrix Module
open scoped Classical
namespace Graviterra.Isolation
open Filter Topology
variable {d k : ℕ} {x : Word d} {g : Gaps d k}


theorem RealCertificate.integral {F : RealGaps d k} (h : RealCertificate g F x) :
    ∃ f, WeakCertificate g f x := by
  obtain ⟨m,z,hm,he⟩ := recurrent (fun p : Idx k × Idx d => F p.1 p.2)
  let f (n : ℕ) : Gaps d k := fun a i => z n (a,i)
  have bound (a i) : Tendsto (fun n => (f n a i:ℝ) - (m n:ℝ)*F a i) atTop (𝓝 0) := he (a,i)
  have eq (i) (a) : Tendsto (fun n => (ext (f n) i a:ℝ) - (m n:ℝ)*extR F i a) atTop (𝓝 0) := by
    cases a
    · simp [extR,ext]
    · exact bound _ _
  have ord : ∀ᶠ n in atTop, ∀ i a b, ext g i a < ext g i b → ext (f n) i a ≤ ext (f n) i b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases lt : ext g i a < ext g i b
    · have cmp : Tendsto (fun n => ((ext (f n) i b - ext (f n) i a : ℤ):ℝ) -
          m n*(extR F i b-extR F i a)) atTop (𝓝 0) := by
        have t := (eq i b).sub (eq i a)
        rw [sub_zero] at t
        refine t.congr' (Eventually.of_forall fun n => ?_)
        push_cast;ring
      filter_upwards [preserve_sign hm cmp (sub_nonneg.mpr (h.monotone i a b lt))] with n hn _
      exact sub_nonneg.mp hn.1
    exact Eventually.of_forall fun _ h' => (lt h').elim
  have fits : ∀ᶠ n in atTop, ∀ a, 0 ≤ score (f n a) x ∧
      (act (F a) (liftW x) = 0 → score (f n a) x = 0) := by
    refine eventually_all.mpr fun a => preserve_sign hm ?_ (h.feasible _)
    have t := tendsto_finsetSum univ fun i _ => (bound a i).mul_const (x i:ℝ)
    simp only [zero_mul,sum_const_zero] at t
    refine t.congr' (Eventually.of_forall fun n => ?_)
    simp only [score,act,liftW,Int.cast_sum,Int.cast_mul,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
  obtain ⟨b,hb⟩ := eventually_atTop.1 (ord.and fits)
  have t : Tendsto (fun i => b+i) atTop atTop := tendsto_atTop_mono
    (fun i => Nat.le_add_left i b) tendsto_id
  obtain ⟨n,hn⟩ := stable (f:=fun i => f (b+i)) h (hm.comp t)
    (fun a i => (bound a i).comp t)
    (fun i a => ((hb (b+i) (Nat.le_add_right b i)).2 a).2)
  obtain ⟨j,l⟩ := hb (b+n) (Nat.le_add_right _ _)
  exact ⟨_,h.nonneg,h.anchor,h.favorable,j,fun a => (l a).1,hn⟩

def LinearPrice (g : Gaps d k) (x : Word d) :=
  ∃ K : ℤ, ∀ B : ℤ, 0 < B → ∃ u : Gaps d k,
    respects g u ∧ (∀ w, valid B w → (win u w ↔ ray x w)) ∧
    ∀ a i, |u a i| ≤ K*B

theorem RealCertificate.linear {F : RealGaps d k} (h : RealCertificate g F x) :
    LinearPrice g x := by
  obtain ⟨_,hf⟩ := h.integral
  exact hf.linear
end Graviterra.Isolation
