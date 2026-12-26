module
public import TetraStereo.ClosureCycles

@[expose] public section
/-!
# Graviterra • Necessity of the simultaneous hiding pattern

Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

The same family of competitors is used for every target. Alternatives
may be represented by an arbitrary competing real presentation.
-/

noncomputable section
namespace Graviterra.Cycles
open Graviterra.Capped Finset
open scoped Classical
variable {P V D : Type} {K : Set (Set P)}

def summary (s : V → D → ℝ) (A : Set V) : Set V :=
  {i | ∀ d, ∃ a ∈ A, s i d ≤ s a d}

theorem normalized [Nonempty D] (s : V → D → ℝ) : Closed (summary s) where
  empty := by ext; simp [summary]
  ext A i h d := ⟨i,h,le_rfl⟩
  mono h _ hi d := by obtain ⟨a,ha,le⟩ := hi d;exact ⟨a,h ha,le⟩
  idem A := by
    ext i
    constructor
    · intro h d
      obtain ⟨a,ha,le⟩ := h d
      obtain ⟨x,hx,h'⟩ := ha d
      exact ⟨x,hx,le.trans h'⟩
    · exact fun h _ => ⟨i,h,le_rfl⟩

def Win [Fintype D] (s : V → D → ℝ) (i : V) (A : Set V) (n : ℕ) :=
  ∃ x : D → ℕ, (∑ d, x d) ≤ n ∧ ∀ a ∈ A, 0 < margin s i x a

def First [Fintype D] (s : Label K → D → ℝ) (t : P → ℕ) :=
  ∀ (i : P) n, Win s (.inl i) (rivals K) n ↔ t i ≤ n

theorem word [Fintype D] {s : V → D → ℝ} {A : Set V} {i : V} (d e : D)
    {k n : ℕ} (cost : 1+k ≤ n)
    (h : ∀ a ∈ A, 0 < s i d - s a d + (k : ℝ) * (s i e - s a e)) :
    Win s i A n := by
  refine ⟨fun z => (if z = d then 1 else 0) + (if z = e then k else 0),?_,?_⟩
  · simpa [sum_add_distrib] using cost
  · intro a ha
    simpa [margin,add_mul,sum_add_distrib,ite_mul] using h a ha

theorem initial [Fintype D] {s : V → D → ℝ} {A : Set V} {i : V} (ne : A.Nonempty)
    (h : i ∈ summary s A) {n : ℕ} (le : n ≤ 1) : ¬ Win s i A n := by
  rintro ⟨x,sz,beat⟩
  by_cases zero : ∀ d, x d = 0
  · obtain ⟨a,ha⟩ := ne
    simpa [margin,zero] using beat a ha
  push Not at zero
  obtain ⟨d,hd⟩ := zero
  have one : x d ≤ ∑ z, x z := single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have unique (e : D) (he : e ≠ d) : x e = 0 := by
    have sub : ({d,e} : Finset D) ⊆ univ := subset_univ _
    have pair := sum_le_sum_of_subset (f := x) sub
    simp [Ne.symm he] at pair
    omega
  obtain ⟨a,ha,hda⟩ := h d
  have gt := beat a ha
  unfold margin at gt
  rw [sum_eq_single d (fun e _ he => by simp [unique e he]) (by simp)] at gt
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hda))) gt

variable [Fintype P]

def table (M : Inc K → ℕ) : Label K → Inc K → ℝ
  | .inl i, v => if High i v then M v else if own v = some i then 1 else 0
  | .inr I, v => if v ∈ I.val then M v else 0

def base (K : Set (Set P)) := table (K := K) (fun _ => 2)
def C (K : Set (Set P)) := summary (base K)

theorem closed [Nonempty P] : Closed (C K) := by
  obtain ⟨v,_⟩ := includes (K := K) (Classical.arbitrary P)
  let _ : Nonempty (Inc K) := ⟨v⟩
  exact normalized _

theorem base_bound (a : Label K) (v : Inc K) : base K a v ≤ 2 := by
  cases a <;> simp [base,table] <;> split_ifs <;> norm_num

theorem initial_all (a : Label K) : a ∈ C K (rivals K) :=
  fun v => ⟨.inr (solo v),⟨_,rfl⟩,by simpa [base,table,solo] using base_bound a v⟩

def below (v : Inc K) : Set (Label K) := Sum.inr '' {I : Rival K | v ∉ I.val}

def lead (v : Inc K) : Label K := match own v with
  | some i => .inl i
  | none => .inr (solo v)

theorem leader (v : Inc K) : lead v ∉ C K (below v) := by
  intro h
  obtain ⟨_,⟨I,hI,rfl⟩,le⟩ := h v
  change v ∉ I.val at hI
  unfold lead at le
  split at le <;> simp_all [base,table,solo] <;> (try split_ifs at le) <;> norm_num at le

theorem inference {v : Inc K} {i : P} (hv : own v = some i) (x : Label K) :
    x ∈ C K (insert (.inl i) (below (step v))) := by
  intro w
  have le := base_bound x w
  by_cases eq : w = step v
  · subst w
    exact ⟨_,Set.mem_insert _ _,by simpa [base,table,next_high hv] using le⟩
  · have mem : step v ∉ (solo w).val := Ne.symm eq
    exact ⟨.inr (solo w),Or.inr ⟨_,mem,rfl⟩,by simpa [base,table,solo] using le⟩

variable {s : Label K → D → ℝ}

def chosen (model : Models (C K) s) (v : Inc K) := (probe model (leader v)).choose

theorem chosen_gt (model : Models (C K) s) (v : Inc K) {I : Rival K} (h : v ∉ I.val) :
    s (.inr I) (chosen model v) < s (lead v) (chosen model v) :=
  (probe model (leader v)).choose_spec _ ⟨I,h,rfl⟩

theorem top (model : Models (C K) s) {v : Inc K} {i : P} (hv : own v = some i)
    (x : Label K) : s x (chosen model (step v)) ≤ s (.inl i) (chosen model (step v)) := by
  let w := step v
  let d := chosen model w
  have cover (a : Label K) := (model _ _).mp (inference hv a) d
  have lead_le : s (lead w) d ≤ s (.inl i) d := by
    obtain ⟨a,h,le⟩ := cover (lead w)
    rcases h with rfl|⟨I,hI,rfl⟩
    · exact le
    · exact False.elim ((chosen_gt model w hI).not_ge le)
  obtain ⟨a,h,le⟩ := cover x
  rcases h with rfl|⟨I,hI,rfl⟩
  · exact le
  · exact le.trans ((chosen_gt model w hI).le.trans lead_le)

theorem has_peak (s : Label K → D → ℝ) (d : D) (v : Inc K) :
    ∃ a, ∀ x, s x d ≤ s a d := by
  obtain ⟨a,_,h⟩ := (univ : Finset (Label K)).exists_max_image (fun a => s a d)
    ⟨lead v,mem_univ _⟩
  exact ⟨a,fun x => h x (mem_univ _)⟩

def peak (model : Models (C K) s) (v : Inc K) :=
  (has_peak s (chosen model v) v).choose

def gap (model : Models (C K) s) (v : Inc K) :=
  s (peak model v) (chosen model v) - s (lead v) (chosen model v)

variable [Fintype D]

theorem two (model : Models (C K) s) {v : Inc K} {i : P} (hv : own v = some i)
    (le : gap model v ≤ gap model (step v)) : Win s (.inl i) (rivals K) 2 := by
  apply word (chosen model v) (chosen model (step v)) (k := 1) (by decide)
  rintro _ ⟨I,rfl⟩
  have h : lead v = .inl i := by simp [lead,hv]
  have good := top model hv (.inr I)
  by_cases inside : v ∈ I.val
  · have gain := chosen_gt model (step v) (apart v inside)
    have high := top model hv (peak model (step v))
    have worst : s (.inr I) (chosen model v) ≤ s (peak model v) (chosen model v) :=
      (has_peak s (chosen model v) v).choose_spec _
    unfold gap at le
    rw [h] at le
    push_cast
    linarith
  · have strict := chosen_gt model v inside
    rw [h] at strict
    push_cast
    linarith

def Late (s : Label K → D → ℝ) := {i | ¬ Win s (.inl i) (rivals K) 2}

theorem necessary (cx : Complex K) (model : Models (C K) s) : Late s ∈ K := by
  by_contra h
  obtain ⟨g,hg⟩ := nonface cx h
  let S := (univ : Finset (Inc K)).filter fun v => grp v = g
  have ne : S.Nonempty := by
    obtain ⟨a,ha,_⟩ := g.property.1
    exact ⟨⟨(g,a),ha⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨v,hv,small⟩ := S.exists_min_image (gap model) ne
  have eq := (mem_filter.mp hv).2
  have mem : own v ∈ some '' Late s := hg (show own v ∈ g.val from eq ▸ v.property)
  obtain ⟨i,hi,hi'⟩ := mem
  exact hi (two model hi'.symm (small _ (mem_filter.mpr ⟨mem_univ _,eq⟩)))

theorem finite_release (model : Models (C K) s) (i : P) :
    ∃ n, Win s (.inl i) (rivals K) n := by
  obtain ⟨v,hv⟩ := includes (K := K) i
  let d := chosen model v
  let e := chosen model (step v)
  let ratio (I : Rival K) := (s (.inr I) d - s (.inl i) d) / (s (.inl i) e - s (.inr I) e)
  obtain ⟨I,_,hi⟩ := (univ : Finset (Rival K)).exists_max_image ratio ⟨solo v,mem_univ _⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (ratio I)
  refine ⟨1+n,word d e le_rfl ?_⟩
  rintro _ ⟨J,rfl⟩
  have good : s (.inr J) e ≤ s (.inl i) e := top model hv _
  by_cases inside : v ∈ J.val
  · have gain : s (.inr J) e < s (.inl i) e :=
      (chosen_gt model (step v) (apart v inside)).trans_le (top model hv _)
    have bound := (div_lt_iff₀ (sub_pos.mpr gain)).mp ((hi J (mem_univ _)).trans_lt hn)
    linarith
  · have strict : s (.inr J) d < s (.inl i) d := by
      simpa [d,lead,hv] using chosen_gt model v inside
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr strict)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr good))

end Graviterra.Cycles
