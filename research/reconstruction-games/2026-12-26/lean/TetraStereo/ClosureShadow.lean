module
public import TetraStereo.ClosureSample

@[expose] public section
/-!
# Graviterra • Heredity of rigidity certificates under suitable countable sampling

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra
-/

noncomputable section
namespace Graviterra.History.Sample
open Graviterra.Capped Finset
open scoped Classical
variable {W Q : Type} {C : Q → Set W → Set W} {A : Set (Tok C)} {b : Q → ℕ}

def trace (A : Set (Tok C)) (q : Q) (d : deck A q) : Set (people A) := Subtype.val ⁻¹' d.val.val
def shadow (A : Set (Tok C)) (q : Q) := hull (Set.range (trace A q))
def seedZero (A : Set (Tok C)) := ∀ q, ∃ d : deck A q, d.val.val = ∅

theorem shadow_closed (zero : seedZero A) (q : Q) : Closed (shadow A q) := by
  obtain ⟨d,empty⟩ := zero q
  exact hull_closed ⟨d,by simp [trace,empty]⟩

abbrev Trials (A : Set (Tok C)) (b : Q → ℕ) :=
  {t : Raw C // Cost b t ∧ uses t ⊆ A}

def read (t : Trials A b) : Set (people A) := Subtype.val ⁻¹' union t.val

theorem generated_shadow (zero : seedZero A) :
    Generates (Mixed (shadow A) b) (read (b := b)) := by
  intro X x
  rw [mixed_iff (shadow_closed zero) (fun q => generated (trace A q))]
  have map (r : ∀ q, Finset (deck A q)) :
      Total (trace A) r = Subtype.val ⁻¹' union (C := C) (fun q => (r q).image Subtype.val) := by
    ext y
    simp [Total,trace,union,join]
  constructor
  · rintro ⟨r,cost,sub,out⟩
    let t : Raw C := fun q => (r q).image Subtype.val
    have use : uses t ⊆ A := by
      apply used.mpr
      intro q d hd
      obtain ⟨e,_,rfl⟩ := mem_image.mp hd
      exact e.property
    refine ⟨⟨t,fun q => card_image_le.trans (cost q),use⟩,?_⟩
    rw [map] at sub out
    exact ⟨sub,out⟩
  · rintro ⟨⟨t,cost,use⟩,sub,out⟩
    have holds (q : Q) (d : {e // e ∈ t q}) : d.val ∈ deck A q := used.mp use q d.property
    let r (q : Q) : Finset (deck A q) := (t q).attach.image fun d => ⟨_,holds q d⟩
    have eq : (fun q => (r q).image Subtype.val) = t := by
      funext q
      ext d
      simp [r,image_image]
    refine ⟨r,fun q => card_image_le.trans (by simpa using cost q),?_⟩
    rw [map,eq]
    exact ⟨sub,out⟩

theorem ct_trials [Fintype Q] (ct : A.Countable) :
    Countable (Trials A b) := by
  have ht : {t : Raw C | ∀ q, (t q : Set (Cut (C q))) ⊆ deck A q}.Countable :=
    Set.countable_pi fun q => fs_count (small_deck ct q)
  have sm : {t : Raw C | Cost b t ∧ uses t ⊆ A}.Countable := by
    apply ht.mono; intro t h; exact used.mp h.2
  exact sm.to_subtype

theorem coat_shadow (zero : seedZero A) (sat : Complete A) (coat : Coatomistic (Mixed C b)) :
    Coatomistic (Mixed (shadow A) b) := by
  have gen := generated_shadow (b := b) zero
  have cl := mixed_closed (shadow A) b
  refine ⟨cl,?_⟩
  intro X x out
  obtain ⟨t,sub,miss⟩ := (gen X x).mp out
  have notIn : x.val ∉ Mixed C b (↑(∅ : Finset W) ∪ union t.val) := by
    rw [coe_empty,Set.empty_union,fixes t.property.1]
    exact miss
  obtain ⟨u,use,cost,inc,no,maxi⟩ := sat.lift x.val x.property ∅ (by simp) _ t.property.2 b notIn
  let f : Trials A b := ⟨u,cost,use⟩
  refine ⟨read f,fun y hy => inc (Or.inr (sub hy)),no,generator_closed cl gen f,?_⟩
  intro Z fix le proper
  obtain ⟨y,hy⟩ : ∃ y, y ∉ Z := by by_contra! h;exact proper (Set.eq_univ_of_forall h)
  obtain ⟨v,large,exclude⟩ := (gen Z y).mp (by rwa [fix])
  have inside : union u ⊆ union v.val :=
    sat.sense _ _ use v.property.2 (fun a ha h => large (le (show (⟨a,ha⟩ : people A) ∈ read f from h)))
  have eq := maxi coat v.val v.property.1 inside
    (fun all => exclude (show y.val ∈ union v.val by rw [all];trivial))
  exact Set.Subset.antisymm (fun z hz => eq (large hz)) le

def Witness (D : Set W → Set W) (o : W) (X : Set W) :=
  X.Finite ∧ X.Nonempty ∧ o ∈ D X ∧
    (∃ Y Z, D Y = Y ∧ D Z = Z ∧ o ∉ Y ∧ o ∉ Z ∧ X ⊆ Y ∪ Z) ∧
    ∀ F, D F = F → o ∉ F → ∃ a ∈ X, a ∉ D (insert o F)

theorem split_shadow (zero : seedZero A) (sat : Complete A) {o : people A}
    {X : Set W} (inX : X ⊆ people A) (bad : Witness (Mixed C b) o.val X) :
    Cell.SplitAt (Mixed (shadow A) b) o := by
  have gen := generated_shadow (b := b) zero
  have cl := mixed_closed (shadow A) b
  obtain ⟨fin,⟨x,hx⟩,inside,⟨Y,Z,fy,fz,my,mz,cover⟩,block⟩ := bad
  let R : Set (people A) := Subtype.val ⁻¹' X
  refine ⟨R,fin.preimage Subtype.val_injective.injOn,⟨⟨x,inX hx⟩,hx⟩,?_,?_,?_⟩
  · by_contra miss
    obtain ⟨t,large,out⟩ := (gen R o).mp miss
    exact inside ⟨_,t.property.1,fun a ha => large
      (show (⟨a,inX ha⟩ : people A) ∈ R from ha),out⟩
  · have pick (F : Set W) (fix : Mixed C b F = F) (miss : o.val ∉ F) :
        ∃ U, Mixed (shadow A) b U = U ∧ o ∉ U ∧ ∀ a ∈ R, a.val ∈ F → a ∈ U := by
      let S := (fin.inter_of_left F).toFinset
      let t : Raw C := fun _ => ∅
      have inc : (S : Set W) ⊆ X ∩ F := by simp [S]
      have out : o.val ∉ Mixed C b (↑S ∪ union t) := by
        have sub : (S : Set W) ∪ union t ⊆ F :=
          Set.union_subset (inc.trans Set.inter_subset_right) (by simp [union,t,Total,join])
        exact fun h => miss (fix ▸ (mixed_closed C b).mono sub h)
      obtain ⟨u,use,cost,got,no,_⟩ := sat.lift o.val o.property S
        (inc.trans (Set.inter_subset_left.trans inX)) t (by simp [uses,t]) b out
      exact ⟨_,generator_closed cl gen ⟨u,cost,use⟩,no,fun a ha fa =>
        got (Or.inl (show a.val ∈ S by simpa [S] using And.intro (show a.val ∈ X from ha) fa))⟩
    obtain ⟨U,fu,mu,u⟩ := pick Y fy my
    obtain ⟨V,fv,mv,v⟩ := pick Z fz mz
    exact ⟨U,V,fu,fv,mu,mv,fun a ha => (cover ha).imp (u a ha) (v a ha)⟩
  · intro F fix miss
    obtain ⟨t,inc,no⟩ := (gen F o).mp (by rwa [fix])
    obtain ⟨a,ha,out⟩ := block _ (fixes t.property.1) no
    have out' : a ∉ Mixed C b (↑({o.val} : Finset W) ∪ union t.val) := by simpa
    obtain ⟨u,use,cost,sub,miss',_⟩ := sat.lift a (inX ha) {o.val}
      (by simp [o.property]) t.val t.property.2 b out'
    refine ⟨⟨a,inX ha⟩,ha,(gen _ _).mpr ⟨⟨u,cost,use⟩,?_,miss'⟩⟩
    rintro y (rfl|hy)
    · exact sub (Or.inl (by simp))
    · exact sub (Or.inr (inc hy))

end Graviterra.History.Sample
