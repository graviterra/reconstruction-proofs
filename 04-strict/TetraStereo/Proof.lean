module
public import TetraStereo.Natural
@[expose] public section
noncomputable section
namespace Graviterra.Scores
open Finset Replication.FiniteBudget Graviterra.Uniform
open scoped Classical
variable {I D : Type} [Fintype I] [Fintype D] {N : ℕ}
/-!
# Graviterra · Strict priorities and the three independent wins
Michael J Reale, Ph.D. and ChatGPT Astra (AI)
-/

def closedBy (s : I → D → ℕ) (m : ℕ) (A : Set I) : Set I :=
  {i | ∀ x : Word D m, ∃ j ∈ A, score (s i) x.val ≤ score (s j) x.val}

def anti (s : I → D → ℕ) (m : ℕ) : Prop :=
  ∀ A i j, i ∉ closedBy s m A → j ∉ closedBy s m A →
    i ∈ closedBy s m (insert j A) → j ∈ closedBy s m (insert i A) → i = j

theorem refine_order (s : I → D → ℕ) (T : ℕ) :
    ∃ t : I → D → ℕ, ∀ x : Word D T,
      Function.Injective (fun i => score (t i) x.val) ∧
      ∀ i j, score (s i) x.val < score (s j) x.val →
        score (t i) x.val < score (t j) x.val := by
  let k := Fintype.card I * T + 1
  let b (i : I) := (Fintype.equivFin I i).val
  let t (i : I) (d : D) := s i d * k + b i
  refine ⟨t,fun x => ?_⟩
  have eq (i) : score (t i) x.val = score (s i) x.val * k + cost x.val * b i := by
    simp only [t,score,cost,mul_add,← mul_assoc,sum_add_distrib,sum_mul]
  have bound (i) : cost x.val * b i < k := by
    have u : b i < Fintype.card I := (Fintype.equivFin I i).isLt
    have h := Nat.mul_le_mul u.le x.property.2
    rw [Nat.mul_comm]
    exact Nat.lt_succ_of_le h
  have strict (i j) (lt : score (s i) x.val < score (s j) x.val) :
      score (t i) x.val < score (t j) x.val := by
    rw [eq,eq]
    have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at h
    have := bound i
    omega
  refine ⟨?_,strict⟩
  intro i j h
  change score (t i) x.val = score (t j) x.val at h
  rcases lt_trichotomy (score (s i) x.val) (score (s j) x.val) with l|e|l
  · exact ((strict i j l).ne h).elim
  · rw [eq,eq,e] at h
    apply (Fintype.equivFin I).injective
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left x.property.1 (Nat.add_left_cancel h)
  exact ((strict j i l).ne h.symm).elim

omit [Fintype I] in
theorem strict_anti (s : I → D → ℕ) (m : ℕ)
    (inj : ∀ x : Word D m, Function.Injective (fun i => score (s i) x.val)) :
    anti s m := by
  intro A i j ni _ fromj fromi
  by_contra ne
  apply ni
  intro x
  obtain ⟨l,hl,e⟩ := fromj x
  rcases hl with rfl|hl
  · obtain ⟨k,hk,u⟩ := fromi x
    rcases hk with rfl|hk
    · exact (ne (inj x (le_antisymm e u))).elim
    exact ⟨k,hk,e.trans u⟩
  exact ⟨l,hl,e⟩

theorem all_prefixes (g : I → D → ℝ) (base : Premise N g)
    (exit : ∃ q, cost q = N+1 ∧ ∀ i, 0 < total (g i) q) :
    ∃ t : Option I → D → ℕ,
      (∀ x : Word D (N+1), Function.Injective (fun a => score (t a) x.val)) ∧
      (∀ x : Word D N, ∃ i, score (t none) x.val < score (t (some i)) x.val) ∧
      (∀ i, ∃ x : Word D N, score (t none) x.val < score (t (some i)) x.val ∧
          ∀ j, j ≠ i → score (t (some j)) x.val < score (t none) x.val) ∧
      (∀ q, cost q = N+1 → (∀ i, 0 < total (g i) q) →
          ∀ i, score (t (some i)) q < score (t none) q) ∧
      (∀ m, N < m → ∀ A, closedBy t m A = A) ∧ ∀ m, anti t m := by
  obtain ⟨r,s,a,b,c⟩ := realize g base
  obtain ⟨t,h⟩ := refine_order (fun i : Option I => i.elim r s) (N+1)
  have block (x : Word D N) : ∃ i, score (t none) x.val < score (t (some i)) x.val := by
    obtain ⟨i,e⟩ := a x
    exact ⟨i,(h ⟨x.val,x.property.1,x.property.2.trans (Nat.le_succ _)⟩).2 none (some i) e⟩
  have priv (i) : ∃ x : Word D N, score (t none) x.val < score (t (some i)) x.val ∧
      ∀ j, j ≠ i → score (t (some j)) x.val < score (t none) x.val := by
    obtain ⟨x,u,v⟩ := b i
    have ord := (h ⟨x.val,x.property.1,x.property.2.trans (Nat.le_succ _)⟩).2
    exact ⟨x,ord none (some i) u,fun j ne => ord (some j) none (v j ne)⟩
  have win (q) (sz : cost q = N+1) (pos : ∀ i, 0 < total (g i) q) (i) :
      score (t (some i)) q < score (t none) q :=
    (h ⟨q,by omega,sz.le⟩).2 (some i) none (c q sz pos i)
  have iden (m) (lt : N < m) (A) : closedBy t m A = A := by
    obtain ⟨q,sz,p⟩ := exit
    ext i
    constructor
    · intro y
      cases i with
      | none =>
        obtain ⟨_|j,hj,e⟩ := y ⟨q,by omega,by omega⟩
        · exact hj
        exact ((win q sz p j).not_ge e).elim
      | some i =>
        obtain ⟨x,u,v⟩ := priv i
        obtain ⟨_|j,hj,e⟩ := y ⟨x.val,x.property.1,x.property.2.trans lt.le⟩
        · exact (u.not_ge e).elim
        by_cases ne : j = i
        · exact ne ▸ hj
        exact (((v j ne).trans u).not_ge e).elim
    exact fun mem _ => ⟨i,mem,le_rfl⟩
  refine ⟨t,fun x => (h x).1,block,priv,win,iden,?_⟩
  intro m
  by_cases lt : N < m
  · intro A i j ni _ e _
    rw [iden m lt] at ni e
    exact e.resolve_right ni
  apply strict_anti
  intro x
  exact (h ⟨x.val,x.property.1,x.property.2.trans (by omega)⟩).1

#print axioms all_prefixes
end Graviterra.Scores
end
namespace Graviterra.Tables
structure Pt where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq

def dot (u x : Pt) :=
  u.a*x.a + u.b*x.b + u.c*x.c + u.d*x.d + u.e*x.e + u.f*x.f

def one : Pt := ⟨1,1,1,1,1,1⟩
def zero : Pt := ⟨0,0,0,0,0,0⟩
def size (x : Pt) : ℕ := dot one x

structure Reading where
  word : Pt
  root : ℕ
  best : ℕ

structure Table where
  mask : Pt
  budget : ℕ
  root : Pt
  pairs : List (Pt × Pt)
  marks : List Reading

def fiftyNine : Table :=
  ⟨⟨0,0,0,0,0,0⟩,10,⟨177,22,22,22,22,91⟩,
    [(⟨186,18,18,18,22,36⟩,⟨2,1,1,2,2,0⟩),
     (⟨191,25,25,11,14,0⟩,⟨1,1,1,1,1,0⟩),
     (⟨179,26,26,17,16,70⟩,⟨1,2,2,1,2,0⟩),
     (⟨176,20,20,14,28,87⟩,⟨1,2,2,1,3,0⟩),
     (⟨182,17,17,12,30,52⟩,⟨1,1,1,1,2,0⟩),
     (⟨180,15,27,17,22,67⟩,⟨1,1,2,1,2,0⟩),
     (⟨176,22,24,18,22,89⟩,⟨1,2,3,1,3,0⟩),
     (⟨176,24,22,18,22,89⟩,⟨1,3,2,1,3,0⟩),
     (⟨180,27,15,17,22,67⟩,⟨1,2,1,1,2,0⟩),
     (⟨181,22,17,18,24,64⟩,⟨2,2,1,2,3,0⟩),
     (⟨183,19,24,18,20,52⟩,⟨2,1,2,2,2,0⟩),
     (⟨181,17,22,18,24,64⟩,⟨2,1,2,2,3,0⟩),
     (⟨183,24,19,18,20,52⟩,⟨2,2,1,2,2,0⟩),
     (⟨0,0,0,155,0,733⟩,⟨1,1,1,2,2,0⟩),
     (⟨98,0,0,81,24,363⟩,⟨1,1,1,2,3,0⟩),
     (⟨26,0,24,129,0,651⟩,⟨1,1,2,2,2,0⟩),
     (⟨124,0,24,55,24,281⟩,⟨1,1,2,2,3,0⟩),
     (⟨26,24,0,129,0,651⟩,⟨1,2,1,2,2,0⟩),
     (⟨124,24,0,55,24,281⟩,⟨1,2,1,2,3,0⟩),
     (⟨52,24,24,103,0,569⟩,⟨1,2,2,2,2,0⟩),
     (⟨150,24,24,29,24,199⟩,⟨1,2,2,2,3,0⟩),
     (⟨50,0,0,129,0,531⟩,⟨2,1,1,3,1,0⟩),
     (⟨148,0,0,55,24,161⟩,⟨2,1,1,3,2,0⟩),
     (⟨76,0,24,103,0,449⟩,⟨2,1,2,3,1,0⟩),
     (⟨174,0,24,29,24,79⟩,⟨2,1,2,3,2,0⟩),
     (⟨76,24,0,103,0,449⟩,⟨2,2,1,3,1,0⟩),
     (⟨174,24,0,29,24,79⟩,⟨2,2,1,3,2,0⟩),
     (⟨102,24,24,77,0,367⟩,⟨2,2,2,3,1,0⟩),
     (⟨155,0,0,0,0,202⟩,⟨5,0,0,0,0,1⟩),
     (⟨155,0,0,0,24,200⟩,⟨5,0,0,0,1,1⟩),
     (⟨155,0,0,24,0,200⟩,⟨5,0,0,1,0,1⟩),
     (⟨155,0,0,24,24,198⟩,⟨5,0,0,1,1,1⟩),
     (⟨155,0,24,0,0,200⟩,⟨5,0,1,0,0,1⟩),
     (⟨155,0,24,0,24,198⟩,⟨5,0,1,0,1,1⟩),
     (⟨155,0,24,24,0,198⟩,⟨5,0,1,1,0,1⟩),
     (⟨155,0,24,24,24,196⟩,⟨5,0,1,1,1,1⟩),
     (⟨155,24,0,0,0,200⟩,⟨5,1,0,0,0,1⟩),
     (⟨155,24,0,0,24,198⟩,⟨5,1,0,0,1,1⟩),
     (⟨155,24,0,24,0,198⟩,⟨5,1,0,1,0,1⟩),
     (⟨155,24,0,24,24,196⟩,⟨5,1,0,1,1,1⟩),
     (⟨155,24,24,0,0,198⟩,⟨5,1,1,0,0,1⟩),
     (⟨155,24,24,0,24,196⟩,⟨5,1,1,0,1,1⟩),
     (⟨155,24,24,24,0,196⟩,⟨5,1,1,1,0,1⟩),
     (⟨155,24,24,24,24,194⟩,⟨5,1,1,1,1,1⟩),
     (⟨179,0,0,0,0,80⟩,⟨6,0,0,0,0,1⟩),
     (⟨179,0,0,0,24,78⟩,⟨6,0,0,0,1,1⟩),
     (⟨179,0,0,24,0,78⟩,⟨6,0,0,1,0,1⟩),
     (⟨179,0,0,24,24,76⟩,⟨6,0,0,1,1,1⟩),
     (⟨179,0,24,0,0,78⟩,⟨6,0,1,0,0,1⟩),
     (⟨179,0,24,0,24,76⟩,⟨6,0,1,0,1,1⟩),
     (⟨179,0,24,24,0,76⟩,⟨6,0,1,1,0,1⟩),
     (⟨179,0,24,24,24,74⟩,⟨6,0,1,1,1,1⟩),
     (⟨179,24,0,0,0,78⟩,⟨6,1,0,0,0,1⟩),
     (⟨179,24,0,0,24,76⟩,⟨6,1,0,0,1,1⟩),
     (⟨179,24,0,24,0,76⟩,⟨6,1,0,1,0,1⟩),
     (⟨179,24,0,24,24,74⟩,⟨6,1,0,1,1,1⟩),
     (⟨179,24,24,0,0,76⟩,⟨6,1,1,0,0,1⟩),
     (⟨179,24,24,0,24,74⟩,⟨6,1,1,0,1,1⟩),
     (⟨179,24,24,24,0,74⟩,⟨6,1,1,1,0,1⟩)],
    [⟨⟨2,2,2,2,3,0⟩,552,548⟩,
     ⟨⟨2,2,2,3,2,0⟩,552,546⟩,
     ⟨⟨6,1,1,1,1,1⟩,1241,1231⟩]⟩


noncomputable def coordinates (x : Pt) : Fin 6 → ℝ :=
  ![x.a,x.b,x.c,x.d,x.e,x.f]

theorem three_marks :
    ∃ u v w, fiftyNine.marks.map Reading.word = [u,v,w] ∧
      LinearIndependent ℝ (![coordinates u,coordinates v,coordinates w] : Fin 3 → Fin 6 → ℝ) := by
  refine ⟨⟨2,2,2,2,3,0⟩,⟨2,2,2,3,2,0⟩,⟨6,1,1,1,1,1⟩, rfl, ?_⟩
  apply Fintype.linearIndependent_iff.mpr
  intro g e i
  have h3 := congrFun e (3 : Fin 6)
  have h4 := congrFun e (4 : Fin 6)
  have h5 := congrFun e (5 : Fin 6)
  simp [Fin.sum_univ_succ, coordinates] at h3 h4 h5
  fin_cases i <;> simp <;> linarith

#print axioms three_marks
end Graviterra.Tables

