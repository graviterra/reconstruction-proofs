module
public import TetraStereo.ClosureBlocks

@[expose] public section
/-!
# Graviterra • A single address of loss of rigidity

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

Padding features are plentiful in each coordinate. This allows every
test that admits a filler to admit one avoiding any specified extra feature.
-/

noncomputable section
namespace Graviterra.History.Cell
open Graviterra.Capped Finset
open scoped Classical

variable {Q : Type} {k r b : Q → ℕ}

structure Sizes (k r : Q → ℕ) : Prop where
  pos : ∀ q, 0 < r q
  le : ∀ q, k q ≤ r q
  cap : ∀ q, r q ≤ k q + 1
  live : ∃ q, 0 < k q ∧ k q < r q

def Match (k r b : Q → ℕ) := ∀ q, min (b q) (r q) = k q

abbrev Tip (k r : Q → ℕ) := ∀ q, {s : Finset (Fin (r q)) // s.card = k q}
abbrev Feat (k r : Q → ℕ) (q : Q) := Fin (r q) ⊕ (Tip k r ⊕ Fin (r q + 1))
abbrev Tests (k r : Q → ℕ) := ∀ q, Finset (Feat k r q)
abbrev Core (k r : Q → ℕ) := Option (Tip k r)

def pad {q : Q} : Fin (r q + 1) → Feat k r q := fun i => .inr (.inr i)
def own {q : Q} : Tip k r → Feat k r q := fun i => .inr (.inl i)
def main {q : Q} : Fin (r q) → Feat k r q := Sum.inl

def marked {q : Q} (e : Feat k r q) : Prop := ∃ i, e = pad i

def S (k r : Q → ℕ) : Core k r → Tests k r
  | none,_ => univ.image main
  | some z,q =>
    if k q = r q then univ.image main else insert (own z) ((z q).val.image main)

def plain {q : Q} (T : Finset (Feat k r q)) := T.filter fun e => ¬ marked e

def Thin (T : Tests k r) := ∃ q, (plain (T q)).card < k q

abbrev Fill (k r : Q → ℕ) :=
  {T : Tests k r // (∀ q, (T q).card = r q) ∧ Thin T}
abbrev Label (k r : Q → ℕ) := Core k r ⊕ Fill k r

def support : Label k r → Tests k r := Sum.elim (S k r) Subtype.val

def Box (T : Tests k r) : Set (Label k r) := {x | ∀ q, T q ⊆ support x q}
def Full (b : Q → ℕ) (T : Tests k r) := ∀ q, (T q).card = min (b q) (r q)

theorem core_size (h : Sizes k r) (a : Core k r) (q : Q) : (S k r a q).card = r q := by
  have inj : Function.Injective (main : Fin (r q) → Feat k r q) := Sum.inl_injective
  cases a with
  | none => simp [S,card_image_of_injective _ inj]
  | some z =>
    by_cases eq : k q = r q
    · simp [S,eq,card_image_of_injective _ inj]
    have miss : own z ∉ (z q).val.image (main : Fin (r q) → Feat k r q) := by
      simp [own,main]
    rw [S,ite_eq_right eq,card_insert_of_notMem miss,card_image_of_injective _ inj,(z q).property]
    have := h.cap q
    have := h.le q
    omega

theorem size (h : Sizes k r) (a : Label k r) (q : Q) : (support a q).card = r q := by
  cases a with
  | inl x => exact core_size h x q
  | inr x => exact x.property.1 q

theorem clean {q : Q} {a : Core k r} {e : Feat k r q}
    (mem : e ∈ S k r a q) : ¬ marked e := by
  rintro ⟨i,rfl⟩
  cases a <;> simp [S,pad,main,own] at mem
  split at mem <;> simp at mem

theorem private_iff {q : Q} {z : Tip k r} {a : Core k r} (exactQ : k q < r q) :
    own z ∈ S k r a q ↔ a = some z := by
  cases a <;> simp [S,own,main,exactQ.ne,eq_comm]

theorem core_inj (h : Sizes k r) {q : Q} (exactQ : k q < r q)
    {a c : Core k r} (sub : S k r a q ⊆ S k r c q) : a = c := by
  have eq := eq_of_subset_of_card_le sub (by rw [core_size h,core_size h])
  cases a with
  | some z => exact ((private_iff exactQ).mp (sub ((private_iff exactQ).mpr rfl))).symm
  | none =>
    cases c with
    | none => rfl
    | some z => exact (private_iff exactQ).mp (eq.ge ((private_iff exactQ).mpr rfl))

theorem fill_one {q : Q} {T : Finset (Feat k r q)} (le : T.card ≤ r q) (e : Feat k r q) :
    ∃ U : Finset (Feat k r q), T ⊆ U ∧ U.card = r q ∧ plain U = plain T ∧ (e ∈ U → e ∈ T) := by
  let P : Finset (Feat k r q) := univ.image pad
  have card : P.card = r q + 1 := by
    unfold P;rw [card_image_of_injective]
    · simp
    · intro i j eq
      simpa [pad] using eq
  have large : r q ≤ (P.erase e).card := by
    by_cases mem : e ∈ P
    · rw [card_erase_of_mem mem];omega
    · rw [erase_eq_of_notMem mem];omega
  obtain ⟨U,tu,sub,sz⟩ := exists_subsuperset_card_eq
    (show T ⊆ T ∪ P.erase e from subset_union_left) le
    (large.trans (card_le_card subset_union_right))
  refine ⟨U,tu,sz,?_,fun inc => (mem_union.mp (sub inc)).resolve_right (notMem_erase _ _)⟩
  ext a
  simp only [plain,mem_filter]
  constructor
  · rintro ⟨ha,out⟩
    refine ⟨(mem_union.mp (sub ha)).resolve_right ?_,out⟩
    intro inP
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_of_mem_erase inP)
    exact out ⟨i,hi.symm⟩
  · exact fun x => ⟨tu x.1,x.2⟩

variable {T U : Tests k r}

theorem spare (full : Full b T) (thin : Thin T) {q : Q} {e : Feat k r q} (miss : e ∉ T q) :
    ∃ x ∈ Box T, e ∉ support x q := by
  let avoid : ∀ j, Feat k r j := Function.update (fun j => pad (0 : Fin (r j + 1))) q e
  choose R sub card pl ok using fun j =>
    fill_one ((full j).le.trans (min_le_right _ _)) (avoid j)
  have thin' : Thin R := by simpa [Thin,pl] using thin
  refine ⟨.inr ⟨R,card,thin'⟩,sub,?_⟩
  simpa [avoid,support] using (mt (ok q) (show avoid q ∉ T q by simpa [avoid]))

theorem only_core (thick : ¬ Thin T) {x : Label k r} (hx : x ∈ Box T) :
    ∃ a : Core k r, x = .inl a := by
  cases x with
  | inl a => exact ⟨a,rfl⟩
  | inr z =>
    obtain ⟨q,hq⟩ := z.property.2
    have sub : plain (T q) ⊆ plain (z.val q) := fun _ h =>
      mem_filter.mpr ⟨hx _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    exact False.elim (thick ⟨q,(card_le_card sub).trans_lt hq⟩)

theorem no_filler (h : ∀ q, k q ≤ (T q).card)
    {a : Core k r} (ha : Sum.inl a ∈ Box T) : ¬ Thin T := by
  rintro ⟨q,thin⟩
  have eq : plain (T q) = T q := filter_true_of_mem (fun e he => clean (ha q he))
  rw [eq] at thin
  exact thin.not_ge (h q)

theorem single_core (sizes : Sizes k r) (full : Full b T) (bad : ¬ Match k r b)
    (thick : ¬ Thin T) {x y : Label k r} (hx : x ∈ Box T) (hy : y ∈ Box T) :
    x = y := by
  obtain ⟨q,hq⟩ := not_forall.mp bad
  have le : k q ≤ (T q).card := (le_of_not_gt (show ¬ (plain (T q)).card < k q
    from fun h => thick ⟨q,h⟩)).trans (card_filter_le _ _)
  have bound := sizes.cap q
  have sz := full q
  have exactQ : k q < r q := by omega
  obtain ⟨a,rfl⟩ := only_core thick hx
  obtain ⟨c,rfl⟩ := only_core thick hy
  have big : S k r a q = T q :=
    (eq_of_subset_of_card_le (show T q ⊆ S k r a q from hx q)
      (by rw [core_size sizes];omega)).symm
  exact congrArg Sum.inl (core_inj sizes exactQ (big.le.trans (hy q)))

theorem incomparable (sizes : Sizes k r) (bad : ¬ Match k r b) (ft : Full b T)
    (fu : Full b U) (ne : (Box T).Nonempty) (sub : Box T ⊆ Box U) : Box U ⊆ Box T := by
  by_cases thin : Thin T
  · have eq : T = U := by
      funext q
      symm
      apply eq_of_subset_of_card_le _ (by rw [ft q,fu q])
      intro e he
      by_contra miss
      obtain ⟨x,hx,avoid⟩ := spare ft thin miss
      exact avoid ((sub hx) q he)
    rw [eq]
  · obtain ⟨x,hx⟩ := ne
    have le (q : Q) : k q ≤ (U q).card := by
      rw [fu q,← ft q]
      exact (le_of_not_gt (show ¬ (plain (T q)).card < k q from fun h => thin ⟨q,h⟩)).trans
        (card_filter_le _ _)
    obtain ⟨a,rfl⟩ := only_core thin hx
    have thick := no_filler le (sub hx)
    intro y hy
    rw [single_core sizes fu bad thick hy (sub hx)]
    exact hx

def center (k r : Q → ℕ) : Label k r := .inl none
def tip (z : Tip k r) : Label k r := .inl (some z)
def tests (z : Tip k r) : Tests k r := fun q => (z q).val.image main

theorem sub_center (z : Tip k r) : center k r ∈ Box (tests z) := by
  intro q
  exact image_mono main (subset_univ _)

theorem sub_tip (z : Tip k r) : tip z ∈ Box (tests z) := by
  intro q
  change _ ⊆ S k r (some z) q
  rw [S]
  split
  · exact image_mono main (subset_univ _)
  · exact subset_insert _ _

theorem ts_card (z : Tip k r) (q : Q) : (tests z q).card = k q := by
  unfold tests
  rw [card_image_of_injective _ (show Function.Injective (main : Fin (r q) → Feat k r q)
    from Sum.inl_injective),(z q).property]

theorem center_box (ft : ∀ q, (T q).card = k q) (hx : center k r ∈ Box T) :
    ∃ z : Tip k r, T = tests z := by
  have pick (q : Q) :
      ∃ s : {s : Finset (Fin (r q)) // s.card = k q}, T q = s.val.image main := by
    let f : Fin (r q) → Feat k r q := main
    have inj : Function.Injective f := Sum.inl_injective
    let t := univ.filter fun i => f i ∈ T q
    have eq : T q = t.image f := by
      ext e
      constructor
      · intro he
        obtain ⟨i,_,rfl⟩ := mem_image.mp (show e ∈ univ.image f from hx q he)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
      · intro he
        obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        exact (mem_filter.mp hi).2
    exact ⟨⟨t,by rw [← card_image_of_injective _ inj,← eq,ft]⟩,eq⟩
  choose z hz using pick
  exact ⟨z,funext hz⟩

theorem tip_unique {z w : Tip k r} (mem : tip w ∈ Box (tests z)) : w = z := by
  funext q
  apply Subtype.ext
  by_cases eq : k q = r q
  · have all (x : Tip k r) : (x q).val = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simp [(x q).property,eq])
    rw [all,all]
  · symm
    apply eq_of_subset_of_card_le _ (by rw [(w q).property,(z q).property])
    intro i hi
    have hm : main i ∈ S k r (some w) q := mem q (mem_image_of_mem _ hi)
    simpa [S,eq,main,own] using hm

theorem pair (z : Tip k r) : Box (tests z) = {center k r, tip z} := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset (sub_center z)
    (Set.singleton_subset_iff.mpr (sub_tip z)))
  intro a ha
  have thick := no_filler (fun q => (ts_card z q).ge) (sub_center z)
  obtain ⟨x,rfl⟩ := only_core thick ha
  cases x with
  | none => exact Or.inl rfl
  | some w => rw [tip_unique (w := w) ha];exact Or.inr rfl

theorem isolated (h : Sizes k r) (z : Tip k r) :
    ∃ U : Tests k r, (∀ q, (U q).card = k q) ∧ Box U = {tip z} := by
  obtain ⟨q,pos,exactQ⟩ := h.live
  let T : Tests k r := fun j => if j = q then {own z} else ∅
  have pick (j : Q) : ∃ s : Finset (Feat k r j),
      T j ⊆ s ∧ s ⊆ S k r (some z) j ∧ s.card = k j := by
    apply exists_subsuperset_card_eq
    · by_cases eq : j = q
      · subst j
        simpa [T] using (private_iff exactQ (z := z) (a := some z)).mpr rfl
      · simp [T,eq]
    · by_cases eq : j = q
      · subst j;simp [T];omega
      · simp [T,eq]
    · rw [core_size h];exact h.le j
  choose U sub inc card using pick
  have mem : tip z ∈ Box U := inc
  refine ⟨U,card,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr mem)⟩
  intro a ha
  obtain ⟨c,rfl⟩ := only_core (no_filler (fun j => (card j).ge) mem) ha
  have eq : c = some z := (private_iff exactQ).mp (ha q (sub q (by simp [T])))
  rw [eq]
  rfl

theorem distinct (h : Sizes k r) : ∃ z w : Tip k r, z ≠ w := by
  have pick (j : Q) : ∃ s : Finset (Fin (r j)), s.card = k j := by
    obtain ⟨s,_,eq⟩ := exists_subset_card_eq
      (show k j ≤ (univ : Finset (Fin (r j))).card by simpa using h.le j)
    exact ⟨s,eq⟩
  choose f hf using pick
  let z : Tip k r := fun j => ⟨_,hf j⟩
  obtain ⟨q,pos,exactQ⟩ := h.live
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (z q).val.card by rwa [(z q).property])
  let U := (univ : Finset (Fin (r q))).erase e
  obtain ⟨s,sub,card⟩ := exists_subset_card_eq
    (show k q ≤ U.card by simp [U,card_erase_of_mem];omega)
  refine ⟨z,Function.update z q ⟨s,card⟩,fun eq => ?_⟩
  have hz := congrArg (fun y : Tip k r => (y q).val) eq
  simp only [Function.update_self] at hz
  rw [hz] at he
  exact notMem_erase _ _ (sub he)

end Graviterra.History.Cell
