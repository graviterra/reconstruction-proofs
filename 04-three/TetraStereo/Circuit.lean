module
public import TetraStereo.SectorDefs
public import TetraStereo.Covariance
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Graviterra · Fractional parts of small affine circuits
Michael J Reale, Ph.D. and ChatGPT Astra (AI) · Graviterra

In sizes four and five the absence of nontrivial integral convex
combinations forces pairwise coprimality and a constant squared
deviation away from the discontinuities.
-/

@[expose] public section
noncomputable section
namespace Graviterra.Circuit
open Finset Graviterra.Criterion
open scoped Classical
set_option maxHeartbeats 1500000

variable {D I J : Type} [Fintype J]

def EmptyHull (w : I → D → ℕ) : Prop :=
  ∀ {K : Type} [Fintype K] (z : K → D → ℕ), Function.Injective z →
    (∀ i, z i = 0 ∨ ∃ t, z i = w t) → ∀ u : K → ℝ, (∀ i, 0 ≤ u i) →
    (∀ i, u i < 1) → (∑ i, u i) = 1 →
    (∀ j, ∃ n : ℤ, ∑ i, u i * (z i j : ℝ) = (n:ℝ)) → False

structure Relation (w : I → D → ℕ) (z : J → D → ℕ) (c : J → ℤ) : Prop where
  inj : Function.Injective z
  sub : ∀ i, z i = 0 ∨ ∃ t, z i = w t
  size : Fintype.card J = 4 ∨ Fintype.card J = 5
  nz : ∀ i, c i ≠ 0
  zero : ∑ i, c i = 0
  vanish : ∀ j, ∑ i, (c i : ℝ) * (z i j : ℝ) = 0
  prim : ∀ r : ℕ, (∀ i, r ∣ (c i).natAbs) → r = 1

variable {w : I → D → ℕ} {z : J → D → ℕ} {c : J → ℤ}

def F (c : J → ℤ) (x : ℝ) : ℝ := ∑ i, Int.fract ((c i:ℝ) * x)

lemma integral (rel : Relation w z c) (x : ℝ) : ∃ n : ℤ, F c x = n := by
  refine ⟨-∑ i, ⌊(c i:ℝ) * x⌋,?_⟩
  simp only [F,Int.fract,sum_sub_distrib,← sum_mul,Int.cast_neg,Int.cast_sum]
  have h : ∑ i, (c i:ℝ) = 0 := by exact_mod_cast rel.zero
  rw [h,zero_mul,zero_sub]

lemma not_one (empty : EmptyHull w) (rel : Relation w z c) (x : ℝ) : F c x ≠ 1 := by
  intro h
  apply empty z rel.inj rel.sub (fun i => Int.fract ((c i:ℝ) * x))
    (fun _ => Int.fract_nonneg _) (fun _ => Int.fract_lt_one _) h
  intro j
  refine ⟨-∑ i, ⌊(c i:ℝ) * x⌋ * (z i j:ℤ),?_⟩
  simp only [Int.fract,sub_mul,sum_sub_distrib,Int.cast_neg,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  have t : (∑ i, (c i:ℝ) * x * (z i j:ℝ)) = x * ∑ i, (c i:ℝ) * (z i j:ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [t,rel.vanish,mul_zero,zero_sub]

lemma lower (empty : EmptyHull w) (rel : Relation w z c) (x : ℝ)
    (live : ∃ i, Int.fract ((c i:ℝ) * x) ≠ 0) : 2 ≤ F c x := by
  obtain ⟨i,h⟩ := live
  have pos : 0 < F c x := sum_pos' (fun _ _ => Int.fract_nonneg _)
    ⟨i,mem_univ i,lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm h)⟩
  obtain ⟨n,hn⟩ := integral rel x
  have np : 0 < n := by exact_mod_cast (pos.trans_eq hn)
  have ne : n ≠ 1 := fun e => not_one empty rel x (by rw [hn,e];norm_num)
  rw [hn]
  exact_mod_cast (show (2:ℤ) ≤ n by omega)

lemma flip (c : J → ℤ) (x : ℝ) :
    F c x + F c (-x) = ((univ.filter fun i => Int.fract ((c i:ℝ)*x) ≠ 0).card : ℝ) := by
  rw [F,F,← sum_add_distrib,← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_neg]
  by_cases h : Int.fract ((c i:ℝ)*x) = 0
  · rw [h,Int.fract_neg_eq_zero.mpr h]
    simp
  rw [Int.fract_neg h,ite_eq_left h]
  ring

lemma four_live (empty : EmptyHull w) (rel : Relation w z c) (x : ℝ)
    (live : ∃ i, Int.fract ((c i:ℝ) * x) ≠ 0) :
    4 ≤ (univ.filter fun i => Int.fract ((c i:ℝ)*x) ≠ 0).card := by
  have pos := lower empty rel x live
  obtain ⟨i,hi⟩ := live
  have neg := lower empty rel (-x) ⟨i,by rw [mul_neg]; exact mt Int.fract_neg_eq_zero.mp hi⟩
  have e : (4:ℝ) ≤ F c x + F c (-x) := by linarith
  rw [flip] at e
  exact_mod_cast e

lemma period (r : ℕ) (pos : 0 < r) (b : ℤ) :
    Int.fract ((b:ℝ)*(r:ℝ)⁻¹) = 0 ↔ r ∣ b.natAbs := by
  have nz : (r:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  rw [Int.fract_eq_zero_iff,← div_eq_mul_inv,← Int.natCast_dvd]
  constructor
  · rintro ⟨k,hk⟩
    rw [eq_div_iff nz,mul_comm] at hk
    exact ⟨k,by exact_mod_cast hk.symm⟩
  rintro ⟨k,hk⟩
  exact ⟨k,by rw [eq_div_iff nz,mul_comm];exact_mod_cast hk.symm⟩

lemma relatively_prime (empty : EmptyHull w) (rel : Relation w z c) :
    ∀ i j, i ≠ j → Nat.Coprime (c i).natAbs (c j).natAbs := by
  intro i j ne
  let r := Nat.gcd (c i).natAbs (c j).natAbs
  have pos : 0 < r := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (rel.nz i))
  apply rel.prim r
  intro t
  by_contra bad
  let x := (r:ℝ)⁻¹
  let S := univ.filter fun k => Int.fract ((c k:ℝ)*x) ≠ 0
  have big : 4 ≤ S.card := four_live empty rel x ⟨t,mt (period r pos _).mp bad⟩
  have mi : i ∉ S := fun h => (mem_filter.mp h).2 ((period _ pos _).mpr (Nat.gcd_dvd_left _ _))
  have mj : j ∉ S := fun h => (mem_filter.mp h).2 ((period _ pos _).mpr (Nat.gcd_dvd_right _ _))
  have bound : (insert i (insert j S)).card ≤ Fintype.card J := card_le_univ _
  rw [card_insert_of_notMem (by simp [ne,mi]),card_insert_of_notMem mj] at bound
  have h := rel.size
  omega

lemma square (empty : EmptyHull w) (rel : Relation w z c) (x : ℝ)
    (live : ∀ i, Int.fract ((c i:ℝ) * x) ≠ 0) :
    4 * (F c x - (Fintype.card J : ℝ)/2)^2 = (Fintype.card J : ℝ) - 4 := by
  have hs := rel.size
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have pos := lower empty rel x ⟨i,live i⟩
  have neg := lower empty rel (-x) ⟨i,by rw [mul_neg];exact mt Int.fract_neg_eq_zero.mp (live i)⟩
  have eq := flip c x
  rw [filter_true_of_mem (fun i _ => live i),card_univ] at eq
  obtain ⟨m,hm⟩ := integral rel x
  have lo : 2 ≤ m := by exact_mod_cast (pos.trans_eq hm)
  have hi : m + 2 ≤ (Fintype.card J : ℤ) := by
    have h : (m:ℝ) + 2 ≤ Fintype.card J := by linarith only [hm,eq,neg]
    exact_mod_cast h
  rw [hm]
  rcases hs with hs|hs
  · rw [hs,show m = 2 by omega]
    norm_num
  rcases (show m = 2 ∨ m = 3 by omega) with rfl|rfl <;> norm_num [hs]

lemma energy (empty : EmptyHull w) (rel : Relation w z c) :
    (∑ i, (1/(c i:ℝ))^2) - (∑ i, 1/(c i:ℝ))^2 = 12 - 2*(Fintype.card J:ℝ) := by
  have eq := covariance c rel.nz rel.zero (relatively_prime empty rel) _ (square empty rel)
  simp only [div_pow,one_pow]
  linarith

private def R (a : ℕ) := 1 / (a:ℝ)

private lemma recip {a : ℕ} (h : 0 < a) : 0 ≤ R a ∧ R a ≤ 1 ∧ (R a)^2 ≤ R a ∧ (R a)^2 ≤ 1 := by
  have p : 1 ≤ (a:ℝ) := by exact_mod_cast h
  have l : 0 ≤ R a := by unfold R; positivity
  have u : R a ≤ 1 := (div_le_one (by linarith : (0:ℝ) < a)).mpr p
  have q : (R a)^2 ≤ R a := by nlinarith only [l,u]
  exact ⟨l,u,q,q.trans u⟩

private lemma half {a : ℕ} (h : 2 ≤ a) : R a ≤ 1/2 ∧ (R a)^2 ≤ 1/4 := by
  have p : 2 ≤ (a:ℝ) := by exact_mod_cast h
  have l := (recip (show 0 < a by omega)).1
  have u : R a ≤ 1/2 := (div_le_iff₀ (by linarith : (0:ℝ) < a)).mpr (by linarith)
  exact ⟨u,by nlinarith only [l,u]⟩

private lemma third {a : ℕ} (h : 3 ≤ a) : (R a)^2 ≤ 1/9 := by
  have p : 3 ≤ (a:ℝ) := by exact_mod_cast h
  have l := (recip (show 0 < a by omega)).1
  have u : R a ≤ 1/3 := (div_le_iff₀ (by linarith : (0:ℝ) < a)).mpr (by linarith)
  nlinarith only [l,u]

variable {p q a b e : ℕ}

private lemma units_four (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (eq : R p ^ 2 + R q ^ 2 + R a ^ 2 + R b ^ 2 - (R p + R q - R a - R b)^2 = 4) :
    p = 1 ∧ q = 1 ∧ a = 1 ∧ b = 1 := by
  have lo : 4 ≤ R p ^ 2 + R q ^ 2 + R a ^ 2 + R b ^ 2 :=
    by linarith only [eq,sq_nonneg (R p + R q - R a - R b)]
  have P := (recip hp).2.2.2
  have Q := (recip hq).2.2.2
  have A := (recip ha).2.2.2
  have B := (recip hb).2.2.2
  have lt : ∀ m : ℕ, 1 ≤ R m ^ 2 → m < 2 := by
    intro m h
    by_contra! big
    linarith only [h,(half big).2]
  have := lt p (by linarith)
  have := lt q (by linarith)
  have := lt a (by linarith)
  have := lt b (by linarith)
  omega

private lemma units_five (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) (mass : p + q = a + b + e)
    (eq : R p ^ 2 + R q ^ 2 + R a ^ 2 + R b ^ 2 + R e ^ 2 -
      (R p + R q - (R a + R b + R e))^2 = 2) :
    min p q = 1 ∧ min a (min b e) = 1 ∧ max a b < max p q := by
  have left : min p q = 1 := by
    by_contra miss
    obtain ⟨P,P2⟩ := half (show 2 ≤ p by omega)
    obtain ⟨Q,Q2⟩ := half (show 2 ≤ q by omega)
    have h := sq_nonneg (R a + R b + R e - (R p + R q) - 1/2)
    linarith only [eq,P,P2,Q,Q2,h,(recip ha).2.2.1,(recip hb).2.2.1,(recip he).2.2.1]
  have right : min a (min b e) = 1 := by
    by_contra miss
    have A := (half (show 2 ≤ a by omega)).2
    have B := (half (show 2 ≤ b by omega)).2
    have E := (half (show 2 ≤ e by omega)).2
    have sq := sq_nonneg (R p + R q - (R a + R b + R e))
    rcases (show 3 ≤ p ∨ 3 ≤ q by omega) with h|h
    · linarith only [eq,sq,A,B,E,third h,(recip hq).2.2.2]
    linarith only [eq,sq,A,B,E,third h,(recip hp).2.2.2]
  exact ⟨left,right,by omega⟩

def Primitive (p q a b : ℕ) : Prop :=
  ∀ d : ℕ, d ∣ p → d ∣ q → d ∣ a → d ∣ b → d = 1

private lemma four (empty : EmptyHull w)
    (inj : Function.Injective w) {r s x y : I} (diff : [r,s,x,y].Nodup)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (prim : Primitive p q a b) (mass : p + q = a + b)
    (eq : (p:ℝ) • counts (w r) + (q:ℝ) • counts (w s) =
      (a:ℝ) • counts (w x) + (b:ℝ) • counts (w y)) :
    p = 1 ∧ q = 1 ∧ a = 1 ∧ b = 1 := by
  let z : Fin 4 → D → ℕ := ![w r,w s,w x,w y]
  let c : Fin 4 → ℤ := ![p,q,-(a:ℤ),-(b:ℤ)]
  have rel : Relation w z c := by
    refine ⟨?_,?_,Or.inl (Fintype.card_fin _),?_,?_,?_,?_⟩
    · intro i j h
      have u : [w r,w s,w x,w y].Nodup := diff.map inj
      simp at u
      fin_cases i <;> fin_cases j <;> simp [z] at h ⊢ <;> grind
    · intro i
      fin_cases i <;> right
      · exact ⟨r,rfl⟩
      · exact ⟨s,rfl⟩
      · exact ⟨x,rfl⟩
      · exact ⟨y,rfl⟩
    · intro i
      fin_cases i <;> simp [c] <;> omega
    · simp [c,Fin.sum_univ_succ]
      omega
    · intro j
      have val := congrFun eq j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,counts] at val
      simp [c,z,Fin.sum_univ_succ]
      linarith only [val]
    intro d h
    apply prim d
    · simpa [c] using h 0
    · simpa [c] using h 1
    · simpa [c] using h 2
    · simpa [c] using h 3
  apply units_four hp hq ha hb
  have id := energy empty rel
  simp [c,Fin.sum_univ_succ] at id
  simp [R]
  linarith only [id]

private lemma five (empty : EmptyHull w) (inj : Function.Injective w)
    (nz : ∀ i, w i ≠ 0) {r s x y : I} (diff : [r,s,x,y].Nodup)
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (he : 0 < e) (prim : Primitive p q a b) (mass : p + q = a + b + e)
    (eq : (p:ℝ) • counts (w r) + (q:ℝ) • counts (w s) =
      (a:ℝ) • counts (w x) + (b:ℝ) • counts (w y)) :
    min p q = 1 ∧ min a (min b e) = 1 ∧ max a b < max p q ∧
      Nat.Coprime (max p q) a ∧ Nat.Coprime (max p q) b := by
  let z : Fin 5 → D → ℕ := ![w r,w s,w x,w y,0]
  let c : Fin 5 → ℤ := ![p,q,-(a:ℤ),-(b:ℤ),-(e:ℤ)]
  have rel : Relation w z c := by
    refine ⟨?_,?_,Or.inr (Fintype.card_fin _),?_,?_,?_,?_⟩
    · intro i j h
      have u : [w r,w s,w x,w y].Nodup := diff.map inj
      simp at u
      fin_cases i <;> fin_cases j <;> simp [z,nz,Ne.symm (nz _)] at h ⊢ <;> grind
    · intro i
      fin_cases i
      · exact Or.inr ⟨r,rfl⟩
      · exact Or.inr ⟨s,rfl⟩
      · exact Or.inr ⟨x,rfl⟩
      · exact Or.inr ⟨y,rfl⟩
      · exact Or.inl rfl
    · intro i
      fin_cases i <;> simp [c] <;> omega
    · simp [c,Fin.sum_univ_succ]
      omega
    · intro j
      have val := congrFun eq j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,counts] at val
      simp [c,z,Fin.sum_univ_succ]
      linarith only [val]
    intro d h
    apply prim d
    · simpa [c] using h 0
    · simpa [c] using h 1
    · simpa [c] using h 2
    · simpa [c] using h 3
  have id := energy empty rel
  simp [c,Fin.sum_univ_succ] at id
  obtain ⟨h1,h2,h3⟩ := units_five hp hq ha hb he mass (by simp [R];linarith only [id])
  refine ⟨h1,h2,h3,?_⟩
  have cop := relatively_prime empty rel
  rcases le_total p q with h|h
  · rw [max_eq_right h]
    exact ⟨by simpa [c] using cop 1 2 (by decide), by simpa [c] using cop 1 3 (by decide)⟩
  rw [max_eq_left h]
  exact ⟨by simpa [c] using cop 0 2 (by decide), by simpa [c] using cop 0 3 (by decide)⟩

lemma primitive_part (hp : 0 < p) (q a b : ℕ) :
    ∃ d P Q A B : ℕ, 0 < d ∧ Primitive P Q A B ∧
      p = d*P ∧ q = d*Q ∧ a = d*A ∧ b = d*B := by
  let d := Nat.gcd (Nat.gcd p q) (Nat.gcd a b)
  have pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ hp)
  have l : d ∣ Nat.gcd p q := Nat.gcd_dvd_left _ _
  have r : d ∣ Nat.gcd a b := Nat.gcd_dvd_right _ _
  obtain ⟨P,hP⟩ := l.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨Q,hQ⟩ := l.trans (Nat.gcd_dvd_right _ _)
  obtain ⟨A,hA⟩ := r.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨B,hB⟩ := r.trans (Nat.gcd_dvd_right _ _)
  refine ⟨d,P,Q,A,B,pos,?_,hP,hQ,hA,hB⟩
  intro n np nq na nb
  have nd : d*n ∣ d := by
    apply Nat.dvd_gcd
    · apply Nat.dvd_gcd
      · exact hP.symm ▸ mul_dvd_mul_left d np
      · exact hQ.symm ▸ mul_dvd_mul_left d nq
    apply Nat.dvd_gcd
    · exact hA.symm ▸ mul_dvd_mul_left d na
    · exact hB.symm ▸ mul_dvd_mul_left d nb
  obtain ⟨m,em⟩ := nd
  have h : 1 = n*m := Nat.eq_of_mul_eq_mul_left pos (by rw [mul_one,← mul_assoc];exact em)
  exact Nat.eq_one_of_dvd_one ⟨m,h⟩

end Graviterra.Circuit

namespace Graviterra.Frontier
open Graviterra.Circuit Graviterra.Criterion
set_option maxHeartbeats 1600000

theorem sector_circuit {I D : Type} {w : I → D → ℕ}
    (empty : EmptyHull w) (inj : Function.Injective w) (nz : ∀ i, w i ≠ 0) : SectorCircuit w := by
  intro r s x y diff p q a b hp hq ha hb eq
  obtain ⟨d,P,Q,A,B,pos,prim,eP,eQ,eA,eB⟩ := primitive_part hp q a b
  rw [eP,eQ,eA,eB] at eq ⊢
  have pP : 0 < P := Nat.pos_of_mul_pos_left (eP ▸ hp)
  have pQ : 0 < Q := Nat.pos_of_mul_pos_left (eQ ▸ hq)
  have pA : 0 < A := Nat.pos_of_mul_pos_left (eA ▸ ha)
  have pB : 0 < B := Nat.pos_of_mul_pos_left (eB ▸ hb)
  have rel : (P:ℝ) • counts (w r) + (Q:ℝ) • counts (w s) =
      (A:ℝ) • counts (w x) + (B:ℝ) • counts (w y) := by
    have rd : (d:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
    simp only [Nat.cast_mul,mul_smul,← smul_add] at eq
    simpa only [inv_smul_smul₀ rd] using congrArg (fun v : D → ℝ => (d:ℝ)⁻¹ • v) eq
  rw [← mul_add,← mul_add]
  constructor
  · intro mass
    obtain ⟨u,v,h,t⟩ := four empty inj diff pP pQ pA pB prim (Nat.eq_of_mul_eq_mul_left pos mass) rel
    simp only [u,v,h,t,and_self]
  intro mass
  have gt : A+B < P+Q := lt_of_mul_lt_mul_left' mass
  let e := P+Q-(A+B)
  obtain ⟨l,rhs,lt,ca,cb⟩ := five empty inj nz diff pP pQ pA pB (show 0 < e by omega)
    prim (show P+Q=A+B+e by omega) rel
  have ee : d*(P+Q)-d*(A+B) = d*e := (Nat.mul_sub _ _ _).symm
  rw [← mul_min,l,mul_one,ee,← mul_min,← mul_min,rhs,mul_one,← mul_max,← mul_max]
  refine ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _,
    rfl,Nat.mul_lt_mul_of_pos_left lt pos,?_⟩
  simpa only [Nat.mul_div_cancel_left _ pos] using And.intro ca cb

#print axioms sector_circuit
end Graviterra.Frontier
end
