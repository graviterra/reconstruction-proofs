module
public import TetraStereo.Cyclic
public import TetraStereo.Layers
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! Graviterra · Simultaneous normalization of a cyclic generator and the top. -/
@[expose] public section
noncomputable section
namespace Graviterra.SmallIndex
open Residues Finset
variable {L : AddSubgroup Point} {P : Finset Point}

def vec (a : Residues.V) : Fin 4 → ℕ := ![a.a,a.b,a.c,a.d]

def pack (f : Fin 4 → ℕ) : Residues.V := ⟨f 0,f 1,f 2,f 3⟩

theorem vec_pack (f : Fin 4 → ℕ) : vec (pack f) = f := by
  funext i
  fin_cases i <;> rfl

theorem ofFn_vec (a : Residues.V) : List.ofFn (vec a) = coords a := by
  simp [List.ofFn_succ,vec,coords]

theorem vec_residue (p : ℕ) (a : Residues.V) (k : ℕ) (i : Fin 4) :
    vec (residue p a k) i = k * vec a i % p := by
  rw [Nat.mul_comm]
  fin_cases i <;> rfl

theorem sorted_rep {p : ℕ} {a : Residues.V} (ha : (p,a) ∈ reps) :
    (coords a).Pairwise (· ≤ ·) := by
  have all : ∀ x ∈ reps, (coords x.2).Pairwise (· ≤ ·) := by decide +kernel
  exact all _ ha

theorem inverse {u p : ℕ} (lo : 2 ≤ p) (hi : p ≤ 6) (hu : u < p) (co : Nat.gcd u p = 1) :
    ∃ v : ℕ, v * u % p = 1 := by
  have all : ∀ n : Fin 7, ∀ m : Fin 6, 2 ≤ n.val → m.val < n.val → Nat.gcd m.val n.val = 1 →
      ∃ v : Fin 6, v.val * m.val % n.val = 1 := by decide +kernel
  obtain ⟨v,hv⟩ := all ⟨p,by omega⟩ ⟨u,by omega⟩ lo hu co
  exact ⟨v.val,hv⟩

theorem simultaneous {p : ℕ} {a x : Residues.V} (ha : (p,a) ∈ reps)
    (e : (coords x).Perm (coords a)) (q : Point) :
    ∃ σ : Equiv.Perm (Fin 4), (∀ i, vec x (σ i) = vec a i) ∧
      ∀ i j, i ≤ j → vec a i = vec a j → q (σ i) ≤ q (σ j) := by
  let key (i : Fin 4) : ℕ ×ₗ ℝ := toLex (vec x i, q i)
  let σ := Tuple.sort key
  have sorted (i j : Fin 4) (h : i ≤ j) :
      vec x (σ i) ≤ vec x (σ j) ∧
      (vec x (σ i) = vec x (σ j) → q (σ i) ≤ q (σ j)) :=
    Prod.Lex.toLex_le_toLex'.mp (Tuple.monotone_sort key h)
  have mo : Monotone (vec x ∘ σ) := fun i j h => (sorted i j h).1
  rw [← ofFn_vec, ← ofFn_vec] at e
  have eq : vec x ∘ σ = vec a := by
    apply List.ofFn_injective
    apply ((σ.ofFn_comp_perm _).trans e).eq_of_pairwise' mo.sortedLE_ofFn.pairwise
    rw [ofFn_vec]
    exact sorted_rep ha
  refine ⟨σ,congrFun eq,fun i j h hh => (sorted i j h).2 ?_⟩
  rw [← eq] at hh
  exact hh

theorem membership (r : Lattice L P) (w : Fin 4 → ℕ)
    (image : P = (range P.card).image (fun k i => ((k*w i%P.card:ℕ):ℝ) / P.card))
    (x : Point) :
    x ∈ L ↔ ∃ k < P.card, ∀ i, Int.fract (x i) = ((k*w i%P.card:ℕ):ℝ) / P.card := by
  classical
  constructor
  · intro hx
    have hm := part_mem r hx
    rw [image] at hm
    obtain ⟨k,hk,e⟩ := mem_image.mp hm
    exact ⟨k,mem_range.mp hk,congrFun e.symm⟩
  rintro ⟨k,hk,e⟩
  have hm : part x ∈ P := by
    rw [image]
    exact mem_image.mpr ⟨k,mem_range.mpr hk, (funext e).symm⟩
  have add := L.add_mem ((r.all _).mp hm).1 (r.integers fun i => ⌊x i⌋)
  convert add using 1
  ext i
  simp [part]

theorem decoded {p u : ℕ} (lo : 2 ≤ p) (hi : p ≤ 6)
    (hu : u < p) (co : Nat.gcd u p = 1)
    (w : Fin 4 → ℕ) (a : Residues.V) (σ : Equiv.Perm (Fin 4))
    (hw : ∀ i, u * w (σ i) % p = vec a i) (x : Point) :
    (∃ k < p, ∀ i, Int.fract (x i) = ((k*w i%p:ℕ):ℝ) / p) ↔
    (∃ k < p, ∀ i, Int.fract (x (σ i)) = ((k*vec a i%p:ℕ):ℝ) / p) := by
  have hp : 0 < p := by omega
  constructor
  · rintro ⟨k,_,e⟩
    obtain ⟨v,hv⟩ := inverse lo hi hu co
    refine ⟨k*v%p,Nat.mod_lt _ hp,fun i => ?_⟩
    have eq : k*v%p * vec a i % p = k*w (σ i)%p := by
      rw [← hw i,Nat.mod_mul_mod,Nat.mul_mod_mod,← Nat.mul_assoc, Nat.mul_assoc k v u]
      rw [← Nat.mod_mul_mod, ← Nat.mul_mod_mod k (v*u),hv,Nat.mul_one,Nat.mod_mul_mod]
    rw [e,eq]
  rintro ⟨k,_,e⟩
  refine ⟨k*u%p,Nat.mod_lt _ hp,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [e,← hw i,Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mul_assoc]

theorem single_digit {x : ℝ} {p m : ℕ} (hp : 0 < p) (large : 1 < x)
    (e : Int.fract x = (m:ℝ) / p) :
    ∃ t : ℕ, p < t ∧ x = (t:ℝ) / p := by
  have pos : (0:ℝ) < p := by exact_mod_cast hp
  have nn := Int.floor_nonneg.mpr (show 0 ≤ x by linarith)
  have cast : (⌊x⌋.toNat:ℝ) = ⌊x⌋ := by exact_mod_cast Int.toNat_of_nonneg nn
  let t := ⌊x⌋.toNat * p + m
  have eq : x = (t:ℝ) / p := by
    simp only [t,Nat.cast_add,Nat.cast_mul,cast,add_div,mul_div_cancel_right₀ _ pos.ne',
      ← e, Int.floor_add_fract]
  refine ⟨t,?_,eq⟩
  rw [eq,one_lt_div pos] at large
  exact_mod_cast large

theorem canonical (r : Lattice L P) (lo : 2 ≤ P.card) (hi : P.card ≤ 6) (q : Point)
    (hq : q ∈ L) (large : ∀ i, 1 < q i) :
    ∃ (σ : Equiv.Perm (Fin 4)) (a b : Residues.V),
      (P.card,a) ∈ reps ∧ Above P.card b ∧ Ordered a b ∧
      (∃ k < P.card, residue P.card b 1 = residue P.card a k) ∧
      (∀ i, q (σ i) = (vec b i : ℝ) / P.card) ∧
      (∀ x : Point, x ∈ L ↔ ∃ k < P.card, ∀ i,
        Int.fract (x (σ i)) = ((k * vec a i % P.card : ℕ) : ℝ) / P.card) := by
  classical
  have hp : 0 < P.card := by omega
  have pos : (0:ℝ) < P.card := by exact_mod_cast hp
  obtain ⟨w,bd,image,empty⟩ := rows r hi
  have allowed : Allowed P.card (pack w) := by
    refine ⟨bd 0,bd 1,bd 2,bd 3,fun k hk hk' => ?_⟩
    have high := empty k hk hk'
    simpa only [pack,wt,residue,Fin.sum_univ_four,Nat.mul_comm k] using high
  obtain ⟨a,ha,u,hu,co,e⟩ := cover _ lo hi _ allowed
  obtain ⟨σ,hw,mon⟩ := simultaneous ha e q
  simp only [vec_residue,vec_pack] at hw
  have hf := fun x => (membership r w image x).trans (decoded lo hi hu co w a σ hw x)
  obtain ⟨k,hk,hd⟩ := (hf q).mp hq
  choose f high eq using fun i => single_digit hp (large (σ i)) (hd i)
  let b := pack f
  have scale (i : Fin 4) : q (σ i) = (vec b i : ℝ) / P.card := by
    rw [show vec b = f from vec_pack f,eq i]
  have order (i j : Fin 4) (le : i ≤ j) (same : vec a i = vec a j) :
      vec b i ≤ vec b j := by
    have h := mon _ _ le same
    rw [scale,scale,div_le_div_iff_of_pos_right pos] at h
    exact_mod_cast h
  refine ⟨σ,a,b,ha,⟨high 0,high 1,high 2,high 3⟩,
    ⟨order 0 1 (by decide),order 1 2 (by decide),order 2 3 (by decide)⟩,
    ⟨k,hk,?_⟩,scale,hf⟩
  have yo (i : Fin 4) : vec (residue P.card b 1) i = vec (residue P.card a k) i := by
    have e := hd i
    rw [scale i, ← one_mul ((vec b i:ℝ) / P.card), ← Nat.cast_one (R:=ℝ),
      fract_scaled _ _ _ hp, div_left_inj₀ pos.ne'] at e
    rw [vec_residue,vec_residue]
    exact_mod_cast e
  exact V.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨yo 0,yo 1,yo 2,yo 3⟩

theorem integer_form {σ : Equiv.Perm (Fin 4)} {a : Residues.V} (r : Lattice L P)
    (lo : 2 ≤ P.card)
    (hf : ∀ x : Point, x ∈ L ↔ ∃ k < P.card, ∀ i,
      Int.fract (x (σ i)) = ((k * vec a i % P.card : ℕ) : ℝ) / P.card) :
    ∀ x : Point, x ∈ L ↔ ∃ k : ℤ, ∀ i, ∃ z : ℤ,
      x (σ i) = (z:ℝ) + (k:ℝ) * (vec a i:ℝ) / P.card := by
  have hp : 0 < P.card := by omega
  let g : Point := fun j => (vec a (σ.symm j):ℝ) / P.card
  have gs (i : Fin 4) : g (σ i) = (vec a i:ℝ) / P.card := by simp [g]
  have gl : g ∈ L := by
    refine (hf g).mpr ⟨1,by omega,fun i => ?_⟩
    rw [gs,← fract_scaled _ _ _ hp,Nat.cast_one,one_mul]
  intro x
  constructor
  · intro hx
    obtain ⟨k,hk,e⟩ := (hf x).mp hx
    refine ⟨k,fun i => ?_⟩
    have h := e i
    rw [← fract_scaled _ _ _ hp,← mul_div_assoc,Int.fract,Int.fract] at h
    refine ⟨⌊x (σ i)⌋ - ⌊(k:ℝ) * (vec a i:ℝ) / P.card⌋,?_⟩
    rw [Int.cast_sub,Int.cast_natCast]
    linarith
  rintro ⟨k,e⟩
  choose z eq using e
  have m := L.add_mem (r.integers fun j => z (σ.symm j)) (L.zsmul_mem gl k)
  convert m using 1
  funext j
  obtain ⟨i,rfl⟩ := σ.surjective j
  simp only [Pi.add_apply,Pi.smul_apply]
  simp only [zsmul_eq_mul,Equiv.symm_apply_apply,gs,eq,mul_div_assoc]

#print axioms canonical
#print axioms integer_form
end Graviterra.SmallIndex
