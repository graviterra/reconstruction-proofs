module
public import TetraStereo.Hull
public import Mathlib.Order.Zorn

@[expose] public section
/-!
# Graviterra · Every facet is necessary, and all of them suffice
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/
noncomputable section
namespace Graviterra.Facets
open Finset Filter Graviterra.Capacity
open scoped Classical
variable {D : Type} [Fintype D]
variable {A : Finset (D → ℝ)} {H : (D → ℕ) → ℝ} {E : Finset (D → ℕ)}
set_option maxHeartbeats 900000

lemma point_outside (data : covers H Set.univ A) :
    ∃ z ∈ P H, ∀ S, ProperFace H S → z ∉ S := by
  obtain ⟨a,ha,_⟩ := data.2 0 trivial
  let z := fun j => a j - 1
  refine ⟨z,fun w => (ev_mono (fun j => sub_le_self (a j) zero_le_one) w).trans
    (data.1 _ ha _ trivial),?_⟩
  intro S face mem
  obtain ⟨y,yp,ny⟩ := Set.not_subset.mp face.2.1.2
  let v := fun n : ℕ => along y z (-(n:ℝ)⁻¹)
  have ev : ∀ᶠ n : ℕ in atTop, ∀ j, v n j ≤ a j := by
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_ge_atTop 1,large zero_lt_one (y j-z j)] with n hn e
    have np : (0:ℝ) < n := by exact_mod_cast hn
    simp only [v,along,z] at *
    field_simp
    linarith
  obtain ⟨n,hn,n1⟩ := (ev.and (eventually_ge_atTop 1)).exists
  have np : (0:ℝ) < n := by exact_mod_cast n1
  have tp : 0 < 1/((n:ℝ)+1) := by positivity
  have tl : 1/((n:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have eq : along y (v n) (1/((n:ℝ)+1)) = z := by
    funext j
    simp only [v,along]
    field_simp
    ring
  have m : v n ∈ P H := fun w => (ev_mono hn w).trans (data.1 _ ha _ trivial)
  exact ny ((face.2.2 _ yp _ m _ tp tl).mp (by rwa [eq])).1

theorem extend_face (data : covers H Set.univ A)
    {S : Set (D → ℝ)} (h : ProperFace H S) : ∃ F, Facet H F ∧ S ⊆ F := by
  obtain ⟨z,hz,avoid⟩ := point_outside data
  have chain : ∀ c ⊆ {s | ProperFace H s}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ u ∈ {s | ProperFace H s}, ∀ s ∈ c, s ⊆ u := by
    intro c sub lin ne
    obtain ⟨T,hT⟩ := ne
    refine ⟨⋃₀ c,?_,fun _ hs => Set.subset_sUnion_of_mem hs⟩
    have p (s) (hs : s ∈ c) : ProperFace H s := sub hs
    refine ⟨(p T hT).1.mono (Set.subset_sUnion_of_mem hT),⟨?_,?_⟩,?_⟩
    · rintro x hx
      obtain ⟨s,hs,hx⟩ := Set.mem_sUnion.mp hx
      exact (p s hs).2.1.1 hx
    · intro all
      obtain ⟨s,hs,hzs⟩ := Set.mem_sUnion.mp (all hz)
      exact avoid s (p s hs) hzs
    intro x hx y hy t tp tl
    simp only [Set.mem_sUnion]
    constructor
    · rintro ⟨s,hs,hm⟩
      obtain ⟨a,b⟩ := ((p s hs).2.2 x hx y hy t tp tl).mp hm
      exact ⟨⟨s,hs,a⟩,s,hs,b⟩
    rintro ⟨⟨s,hs,hxs⟩,r,hr,hyr⟩
    rcases lin.total hs hr with l|l
    · exact ⟨r,hr,((p r hr).2.2 x hx y hy t tp tl).mpr ⟨l hxs,hyr⟩⟩
    exact ⟨s,hs,((p s hs).2.2 x hx y hy t tp tl).mpr ⟨hxs,l hyr⟩⟩
  obtain ⟨F,sub,hf⟩ := zorn_subset_nonempty _ chain S h
  exact ⟨F,⟨hf.1,fun _ hg le => Set.Subset.antisymm le (hf.2 hg le)⟩,sub⟩

def faceAt (H : (D → ℕ) → ℝ) (y : D → ℝ) :=
  {x ∈ P H | ∃ c : ℝ, 0 < c ∧ ∀ w, H w - eval x w ≤ c * (H w - eval y w)}

lemma facial {y z : D → ℝ} (hy : y ∈ P H) (hz : z ∈ P H) (bad : z ∉ faceAt H y) :
    ProperFace H (faceAt H y) := by
  refine ⟨⟨y,hy,1,zero_lt_one,by simp⟩,⟨fun _ h => h.1,fun h => bad (h hz)⟩,?_⟩
  intro u hu v hv t tp tl
  have s := sub_pos.mpr tl
  constructor
  · rintro ⟨_,c,hc,b⟩
    refine ⟨⟨hu,c/t,by positivity,?_⟩,hv,c/(1-t),by positivity,?_⟩
    · intro w
      rw [div_mul_eq_mul_div,le_div_iff₀ tp]
      specialize b w
      rw [linear] at b
      linarith only [b,mul_le_mul_of_nonneg_left (hv w) s.le]
    intro w
    rw [div_mul_eq_mul_div,le_div_iff₀ s]
    specialize b w
    rw [linear] at b
    linarith only [b,mul_le_mul_of_nonneg_left (hu w) tp.le]
  rintro ⟨⟨_,a,ha,ba⟩,_,b,hb,bb⟩
  refine ⟨?_,t*a+(1-t)*b,by positivity,?_⟩
  · intro w
    rw [linear]
    linarith only [mul_le_mul_of_nonneg_left (hu w) tp.le,mul_le_mul_of_nonneg_left (hv w) s.le]
  intro w
  rw [linear]
  linarith only [mul_le_mul_of_nonneg_left (ba w) tp.le,mul_le_mul_of_nonneg_left (bb w) s.le]

lemma boundary (data : covers H Set.univ A) {x : D → ℝ} (bad : x ∉ P H) :
    ∃ F, Facet H F ∧ ∀ p, F = Cut H p → H p < eval x p := by
  obtain ⟨a,ha,_⟩ := data.2 0 trivial
  let z := fun j => a j - |x j - a j| - 1
  have lt (j) : z j < a j := by unfold z; linarith [abs_nonneg (x j - a j)]
  have hz : z ∈ P H := fun w =>
    (ev_mono (fun j => (lt j).le) w).trans (data.1 _ ha _ trivial)
  let B := {t : ℝ | along x z t ∈ P H}
  have hhalf : (1/2 : ℝ) ∈ B := by
    intro p
    refine (ev_mono (fun j => ?_) p).trans (data.1 _ ha _ trivial)
    unfold along z
    linarith [le_abs_self (x j-a j)]
  let r := sSup B
  have bound (p) (pos : 0 < eval x p - eval z p) :
      (H p - eval z p)/(eval x p - eval z p) ∈ upperBounds B := by
    intro b hb
    have e : eval (along x z b) p ≤ H p := hb p
    rw [linear] at e
    apply (le_div_iff₀ pos).mpr
    linarith
  have ne : B.Nonempty := ⟨_,hhalf⟩
  obtain ⟨w,viol⟩ : ∃ w, H w < eval x w := by
    by_contra! h
    exact bad h
  have pw : 0 < eval x w - eval z w := by linarith [hz w]
  have bdd : BddAbove B := ⟨_,bound w pw⟩
  have rp : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_csSup bdd hhalf)
  have rl : r < 1 := (csSup_le ne (bound w pw)).trans_lt
    ((div_lt_one pw).mpr (by linarith))
  let y := along x z r
  have hy : y ∈ P H := by
    intro p
    unfold y
    rw [linear]
    by_cases pos : 0 < eval x p - eval z p
    · have h := (le_div_iff₀ pos).mp (show r ≤ _ from csSup_le ne (bound p pos))
      linarith only [h]
    linarith only [hz p,mul_nonpos_of_nonneg_of_nonpos rp.le (le_of_not_gt pos)]
  have out : z ∉ faceAt H y := by
    rintro ⟨_,c,cp,ineq⟩
    have hb : r + r/c ∈ B := by
      intro p
      rw [linear]
      specialize ineq p
      have h := hy p
      unfold y at ineq h
      rw [linear] at ineq h
      field_simp
      linarith only [ineq,h]
    exact (lt_add_of_pos_right r (div_pos rp cp)).not_ge (le_csSup bdd hb)
  obtain ⟨F,hF,sub⟩ := extend_face data (facial hy hz out)
  refine ⟨F,hF,?_⟩
  rintro p rfl
  have act := (show y ∈ Cut H p from sub ⟨hy,1,zero_lt_one,by simp⟩).2
  have nz : p ≠ 0 := by
    rintro rfl
    apply hF.1.2.1.2
    intro v hv
    obtain ⟨b,_,eq⟩ := data.2 0 trivial
    exact ⟨hv,by rw [← eq];simp [eval]⟩
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! h
    exact nz (funext fun j => Nat.eq_zero_of_le_zero (h j))
  have sl := (ev_strict (fun j => (lt j).le) (lt j) hj).trans_le (data.1 _ ha p trivial)
  unfold y at act
  rw [linear] at act
  by_contra! h
  linarith only [act,mul_le_mul_of_nonneg_left h rp.le,
    mul_lt_mul_of_pos_left sl (sub_pos.mpr rl)]

theorem facets_iff (data : covers H Set.univ A) :
    CompletePanel H E ↔ ∀ S, Facet H S → ∃ p ∈ E, S = Cut H p := by
  constructor
  · intro h
    exact (all_facets data ⟨E,h⟩).mp h
  intro all x hx
  change x ∈ P H
  by_contra bad
  obtain ⟨F,hF,gt⟩ := boundary data bad
  obtain ⟨p,hp,e⟩ := all F hF
  exact (gt p e).not_ge (hx p hp)

theorem spare_facets [DecidableEq D] {m : ℕ} (room : A.card < m)
    (data : covers H Set.univ A) (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) :
    Determines H m E ↔
      (∀ S, Facet H S → ∃ p ∈ E, S = Cut H p) ∧
      (∀ a ∈ A, ∀ T : Finset D, T.card + A.card ≤ m+1 →
        ∃ w ∈ E, strictAt A a w ∧ ∀ j ∈ T, 0 < w j) := by
  rw [← facets_iff data]
  exact spare_iff A H E m room data ha

#print axioms spare_facets

lemma subsume (data : covers H Set.univ A) {p q : D → ℕ}
    (rows : ∀ a ∈ A, eval a p = H p → eval a q = H q)
    (support : ∀ j, 0 < q j → 0 < p j) : Cut H p ⊆ Cut H q := by
  rintro x ⟨xp,eq⟩
  have fit : ∀ᶠ n : ℕ in atTop, ∀ j, q j ≤ n * p j := by
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_ge_atTop (q j)] with n hn
    rcases Nat.eq_zero_or_pos (q j) with e|e
    · simp [e]
    exact hn.trans (Nat.le_mul_of_pos_right n (support j e))
  have maxA : ∀ᶠ n : ℕ in atTop, ∀ a ∈ A,
      (n:ℝ) * eval a p - eval a q ≤ n * H p - H q := by
    apply A.eventually_all.mpr
    intro a ha
    rcases (data.1 a ha p trivial).eq_or_lt with e|e
    · exact Eventually.of_forall fun n => by rw [rows _ ha e,e]
    filter_upwards [large (sub_pos.mpr e) (eval a q - H q)] with n h
    linarith
  obtain ⟨n,hf,hm⟩ := (fit.and maxA).exists
  let v := fun j => n * p j - q j
  have ev (a : D → ℝ) : eval a v = n * eval a p - eval a q := by
    simp only [eval,v,Nat.cast_sub (hf _),Nat.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]
  obtain ⟨a,ha,hv⟩ := data.2 v trivial
  have comp := (xp v).trans_eq hv.symm
  rw [ev,ev,eq] at comp
  exact ⟨xp,le_antisymm (xp q) (by linarith [hm a ha])⟩

theorem cuts_finite (data : covers H Set.univ A) : (Set.range (Cut H)).Finite := by
  let key := fun p : D → ℕ =>
    (({a : A | eval a.val p = H p} : Set A),({j | 0 < p j} : Set D))
  have sub (p q : D → ℕ) (e : key p = key q) : Cut H p ⊆ Cut H q := by
    apply subsume data
    · intro a ha hp
      change (⟨a,ha⟩ : A) ∈ (key q).1
      rw [← e]
      exact hp
    intro j hj
    change j ∈ (key p).2
    rw [e]
    exact hj
  have f : (Set.range key).Finite := Set.toFinite _
  let rep (b : Set.range key) := Classical.choose b.property
  refine (Set.finite_range (fun b => Cut H (rep b))).subset ?_
  rintro _ ⟨p,rfl⟩
  let b : Set.range key := ⟨key p,p,rfl⟩
  have e : key (rep b) = key p := Classical.choose_spec b.property
  exact ⟨b,Set.Subset.antisymm (sub _ _ e) (sub _ _ e.symm)⟩

theorem panel_iff_normals (data : covers H Set.univ A) :
    (∃ B, CompletePanel H B) ↔ ∀ S, Facet H S → ∃ p, S = Cut H p := by
  constructor
  · rintro ⟨B,h⟩ S hs
    obtain ⟨p,_,e⟩ := (facets_iff data).mp h S hs
    exact ⟨p,e⟩
  intro normals
  have f : {S | Facet H S}.Finite := (cuts_finite data).subset (by
    intro S h
    obtain ⟨w,e⟩ := normals S h
    exact ⟨w,e.symm⟩)
  let _ := f.fintype
  let rep (S : {S | Facet H S}) := Classical.choose (normals S.val S.property)
  refine ⟨univ.image rep,(facets_iff data).mpr ?_⟩
  intro S hs
  exact ⟨rep ⟨S,hs⟩,mem_image_of_mem _ (mem_univ _),Classical.choose_spec (normals S hs)⟩

theorem exact_price [Nontrivial D] [DecidableEq D] {m : ℕ}
    (room : A.card < m) (data : covers H Set.univ A)
    (ha : ∀ a ∈ A, ∃ w, strictAt A a w ∧ ∀ j, 0 < w j) (n : ℕ) :
    (∃ E : Finset (D → ℕ), E.card ≤ n ∧ Determines H m E) ↔
      (∀ S, Facet H S → ∃ p, S = Cut H p) ∧ {S | Facet H S}.ncard + A.card ≤ n := by
  constructor
  · rintro ⟨E,he,h⟩
    have rep : ∃ B, CompletePanel H B :=
      ⟨E,(facets_iff data).mpr (((spare_facets room data ha).mp h).1)⟩
    exact ⟨(panel_iff_normals data).mp rep,(facet_cost room data ha rep n).mp ⟨E,he,h⟩⟩
  rintro ⟨normals,h⟩
  exact (facet_cost room data ha ((panel_iff_normals data).mpr normals) n).mpr h

#print axioms exact_price

theorem expose_vertex (data : covers H Set.univ A) {a : D → ℝ}
    (h : a ∈ (P H).extremePoints ℝ) :
    a ∈ A ∧ ∃ w, strictAt A a w ∧ ∀ j, 0 < w j := by
  have ha : a ∈ A := vertices_subset data h
  have ex : ∃ p, strictAt A a p := by
    by_contra! bad
    have small : covers H Set.univ (A.erase a) := by
      refine ⟨fun x hx => data.1 x (mem_of_mem_erase hx),?_⟩
      intro w _
      obtain ⟨x,hx,eq⟩ := data.2 w trivial
      by_cases e : x = a
      · subst x
        specialize bad w
        unfold strictAt at bad
        push Not at bad
        obtain ⟨y,hy,ne,le⟩ := bad
        exact ⟨y,mem_erase.mpr ⟨ne,hy⟩,le_antisymm (data.1 _ hy w trivial) (eq.symm.trans_le le)⟩
      exact ⟨x,mem_erase.mpr ⟨e,hx⟩,eq⟩
    exact notMem_erase _ _ (vertices_subset small h)
  obtain ⟨p,hp⟩ := ex
  let v := fun n : ℕ => fun j => n*p j+1
  have ev (y : D → ℝ) (n : ℕ) : eval y (v n) = n * eval y p + ∑ j, y j := by
    simp [eval,v,add_mul,mul_assoc,sum_add_distrib,mul_sum]
  have hu : ∀ᶠ n : ℕ in atTop, ∀ y ∈ A, y ≠ a → eval y (v n) < eval a (v n) := by
    apply A.eventually_all.mpr
    intro y hy
    by_cases e : y = a
    · exact Eventually.of_forall fun _ he => (he e).elim
    filter_upwards [large (sub_pos.mpr (hp y hy e)) ((∑ j, a j) - ∑ j, y j)] with n hn
    intro _
    rw [ev,ev]
    linarith
  obtain ⟨n,hn⟩ := hu.exists
  exact ⟨ha,v n,hn,fun j => Nat.succ_pos _⟩

#print axioms expose_vertex

end Graviterra.Facets

