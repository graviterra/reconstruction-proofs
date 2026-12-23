module
public import TetraStereo.Start
public import Mathlib.Data.List.Sort
@[expose] public section
/-! Graviterra · Exhaustive lookup up to units and coordinate permutations. -/
namespace Graviterra.Residues
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

def cube (p : ℕ) := (List.range p).flatMap fun a =>
  (List.range p).flatMap fun b =>
  (List.range p).flatMap fun c =>
  (List.range p).map fun d => V.mk a b c d

def ok (p : ℕ) (x : V) : Bool :=
  ((List.range p).all fun k => k == 0 || p < wt (residue p x k))

def ins (x : ℕ) : List ℕ → List ℕ
 | [] => [x]
 | y::ys => if x ≤ y then x::y::ys else y::ins x ys

def chain : List ℕ → List ℕ
 | [] => []
 | x::xs => ins x (chain xs)

theorem rearrange (xs : List ℕ) : List.Perm xs (chain xs) := by
  have aux (x : ℕ) (ys : List ℕ) : List.Perm (x::ys) (ins x ys) := by
    induction ys with
    | nil => exact List.Perm.refl _
    | cons y ys ih =>
      rw [ins]
      split
      · exact List.Perm.refl _
      · exact (List.Perm.swap y x ys).trans (ih.cons y)
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (ih.cons x).trans (aux x _)

def equal : List ℕ → List ℕ → Bool
 | [],[] => true
 | x::xs,y::ys => x == y && equal xs ys
 | _,_ => false

theorem eq_of_equal {x y : List ℕ} (h : equal x y) : x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [equal]
  | cons x xs ih =>
    cases y with
    | nil => simp [equal] at h
    | cons y ys =>
      simp [equal] at h
      rw [h.1,ih h.2]
def find (p : ℕ) (x : V) : Bool :=
  (List.range p).any fun k => Nat.gcd k p == 1 &&
    reps.any fun y => p == y.1 && equal (chain (coords (residue p x k))) (coords y.2)

def allOK (p : ℕ) : Bool := (cube p).all fun x => !(ok p x) || find p x

private theorem passed : [2,3,4,5,6].all allOK := by decide +kernel

theorem cover (p : ℕ) (lo : 2 ≤ p) (hi : p ≤ 6) (x : V) (h : Allowed p x) :
    ∃ y, (p,y) ∈ reps ∧ Equivalent p x y := by
  obtain ⟨aa,bb,cc,dd,all⟩ := h
  have mem : x ∈ cube p := by
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr aa,List.mem_flatMap.mpr
      ⟨_,List.mem_range.mpr bb,List.mem_flatMap.mpr
      ⟨_,List.mem_range.mpr cc,List.mem_map.mpr ⟨_,List.mem_range.mpr dd,rfl⟩⟩⟩⟩
  have test : ok p x := by
    refine List.all_eq_true.mpr ?_
    intro k hk
    by_cases z : k = 0
    · simp [z]
    exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (all _ (by omega) (List.mem_range.mp hk))))
  have hp : p ∈ [2,3,4,5,6] := by simp; omega
  have good := List.all_eq_true.mp (List.all_eq_true.mp passed p hp) x mem
  simp only [test,Bool.not_true,Bool.false_or,find] at good
  obtain ⟨k,hk,ha⟩ := List.any_eq_true.mp good
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨⟨r,y⟩,hy,he⟩ := List.any_eq_true.mp hv
  simp only [Bool.and_eq_true,beq_iff_eq] at he
  obtain ⟨rfl,eq⟩ := he
  exact ⟨y,hy,k,List.mem_range.mp hk,eq_of_beq hu,by rw [← eq_of_equal eq]; exact rearrange _⟩

theorem catalogue :
    reps.length = 30 ∧ reps.Nodup ∧ roots.length = 140 ∧ roots.Nodup ∧
    reps.all (fun y => ok y.1 y.2 && (y.2.a == 1 || y.2.b == 1)) = true ∧
    reps.all (fun y => (List.range y.1).all fun k => roots.contains (make y.1 y.2 k)) = true :=
  by decide +kernel

theorem all_roots (p : ℕ) (a : V) (ha : (p,a) ∈ reps) (k : ℕ) (hk : k < p) :
    make p a k ∈ roots := by
  have all := List.all_eq_true.mp catalogue.2.2.2.2.2 _ ha
  exact List.contains_iff_mem.mp (List.all_eq_true.mp all k (List.mem_range.mpr hk))

private theorem position (p x : ℕ) (hp : 0 < p) (hx : p < x) :
    ∃ i, x = axisBase p (x%p) + i*p := by
  have eq := Nat.mod_add_div x p
  have high : 1 ≤ x/p := by rw [Nat.le_div_iff_mul_le hp]; omega
  unfold axisBase
  split
  · rename_i hr
    have two : 2 ≤ x/p := by
      by_contra h
      have one : x/p=1 := by omega
      rw [one,Nat.mul_one] at eq
      omega
    refine ⟨x/p-2,?_⟩
    rw [Nat.sub_mul, Nat.mul_comm (x/p)]
    have htw := Nat.mul_le_mul_left p two
    omega
  · refine ⟨x/p-1,?_⟩
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm (x/p)]
    have := Nat.mul_le_mul_left p high
    omega

theorem all_shifts (p : ℕ) (a : V) (ha : (p,a) ∈ reps) (hp : 0 < p)
    (k : ℕ) (hk : k < p) (q : V) (hq : Above p q) (cap : wt q ≤ 30*p)
    (hr : residue p q 1 = residue p a k) :
    ∃ r ∈ roots, r = make p a k ∧ ∃ t, Shift r t = q ∧ wt t ≤ r.n := by
  obtain ⟨i,hi⟩ := position p q.a hp hq.1
  obtain ⟨j,hj⟩ := position p q.b hp hq.2.1
  obtain ⟨l,hl⟩ := position p q.c hp hq.2.2.1
  obtain ⟨m,hm⟩ := position p q.d hp hq.2.2.2
  let t := V.mk i j l m
  refine ⟨make p a k,all_roots p a ha k hk,rfl,t,?_⟩
  have hs : Shift (make p a k) t = q := by
    unfold Shift make
    rw [←hr]
    simp only [residue,Nat.mul_one,t,←hi,←hj,←hl,←hm]
  refine ⟨hs,?_⟩
  rw [←hs] at cap
  change wt t ≤ (30*p-wt (make p a k).u)/p
  rw [Nat.le_div_iff_mul_le hp]
  simp only [wt,Shift,make,Nat.add_mul] at cap ⊢
  omega
end Graviterra.Residues
