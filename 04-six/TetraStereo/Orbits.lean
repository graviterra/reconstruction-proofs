module
public import TetraStereo.Search

/-!
# Graviterra · Reducing the four-probe search by symmetry

Michael J Reale, Ph.D. and ChatGPT Astra (AI)

All coordinate permutations preserve the separation property. At most
two parity patterns can be missing in the candidate cases that matter.
A direct finite test reduces these patterns to a short list of pairs.
-/

namespace Graviterra.Four
open Finset Graviterra.Uniform
open scoped Classical

@[expose] public def flip (n : ℕ) (x : Q) : Q :=
  if n = 0 then ⟨x.b,x.a,x.c,x.d⟩ else
  if n = 1 then ⟨x.a,x.c,x.b,x.d⟩ else ⟨x.a,x.b,x.d,x.c⟩

private lemma twice (n) (x : Q) : flip n (flip n x) = x := by
  simp only [flip]
  split_ifs <;> rfl

private lemma weight (n) (x : Q) : wt (flip n x) = wt x := by
  simp only [flip]
  split_ifs <;> simp only [wt] <;> omega

private lemma transform (n N : ℕ) (U : Finset Q) (h : Clean N U) :
    Clean N (U.image (flip n)) := by
  intro x small cap
  obtain ⟨f,neg,add,mul,nn,strict⟩ := h (flip n x) (by rwa [weight]) (by rwa [weight])
  refine ⟨f ∘ flip n,neg,?_,?_,?_,?_⟩
  · intro u v
    have eq : flip n (plus u v) = plus (flip n u) (flip n v) := by
      simp only [flip]
      split_ifs <;> rfl
    simp only [Function.comp_apply,eq,add]
  · intro c u
    have eq : flip n (times c u) = times c (flip n u) := by
      simp only [flip]
      split_ifs <;> rfl
    simp only [Function.comp_apply,eq,mul]
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    simpa only [Function.comp_apply,twice] using nn u hu
  intro p hp q hq diff
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
  simpa only [Function.comp_apply,twice] using
    strict u hu v hv (fun e => diff (congrArg (flip n) e))

@[expose] public def act (n c : ℕ) : ℕ := code (flip n (digit c))

private lemma acts (n) (x : Q) : code (flip n x) = act n (code x) := by
  have t : digit (code x) = Q.mk (x.a%2) (x.b%2) (x.c%2) (x.d%2) := by
    simp only [digit,code]
    congr 1 <;> omega
  rw [act,t]
  simp only [flip]
  split_ifs <;> simp [code]

private lemma inv (n c : ℕ) (lo : 0 < c) (hi : c < 16) :
    0 < act n c ∧ act n c < 16 ∧ act n (act n c) = c := by
  have e : code (digit c) = c := by simp only [code,digit]; omega
  have e' : act n (act n c) = c := by
    change act n (code (flip n (digit c))) = c
    rw [←acts,twice,e]
  have nz : act n c ≠ 0 := by
    intro eq
    have z : act n 0 = 0 := by
      simp only [act,flip]
      split_ifs <;> rfl
    rw [eq,z] at e'
    omega
  refine ⟨Nat.pos_of_ne_zero nz,?_,e'⟩
  unfold act code
  omega

private theorem transport {N a b : ℕ} (n : ℕ) (h : Attains N a b) :
    Attains N (act n a) (act n b) := by
  obtain ⟨U,ok,cost,live⟩ := h
  refine ⟨U.image (flip n),transform n N U ok,?_,?_⟩
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [weight]
    exact cost u hu
  intro p lo hi na nb
  obtain ⟨s,t,e⟩ := inv n p lo hi
  obtain ⟨x,hx,eq⟩ := live _ s t
    (fun f => na (e.symm.trans (congrArg (act n) f)))
    (fun f => nb (e.symm.trans (congrArg (act n) f)))
  exact ⟨flip n x,mem_image_of_mem _ hx,by rw [acts,eq,e]⟩

@[expose] public def choicesOfOrder : List (List ℕ) :=
  [[], [0], [1], [2], [0, 1], [0, 2], [1, 0], [1, 2], [2, 1], [0, 1, 0], [0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 1], [2, 1, 0], [0, 1, 0, 2], [0, 1, 2, 1], [0, 2, 1, 0], [1, 0, 2, 1], [1, 2, 1, 0], [0, 1, 0, 2, 1], [0, 1, 2, 1, 0], [1, 0, 2, 1, 0], [0, 1, 0, 2, 1, 0]]

@[expose] public def orderCode (s : List ℕ) (a : ℕ) := s.foldr act a

private theorem reorder {N a b : ℕ} (h : Attains N a b) (s) :
    Attains N (orderCode s a) (orderCode s b) := by
  induction s with
  | nil => exact h
  | cons n s ih => exact transport n ih

@[expose] public def covers (roots : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  choicesOfOrder.any fun s =>
    let pair := (orderCode s a,orderCode s b)
    decide (pair ∈ roots ∨ pair.swap ∈ roots)

private theorem orbit {N a b : ℕ} {roots : List (ℕ × ℕ)} (h : Attains N a b)
    (test : covers roots a b) (excluded : ∀ t ∈ roots, ¬ Attains N t.1 t.2) : False := by
  simp only [covers,List.any_eq_true,decide_eq_true_eq] at test
  obtain ⟨s,_,mem⟩ := test
  have moved := reorder h s
  rcases mem with one|two
  · exact excluded _ one moved
  obtain ⟨U,c,p,q⟩ := moved
  exact excluded _ two ⟨U,c,p,fun i u v e d => q i u v d e⟩

private def pool : Finset ℕ := (range 16).erase 0

private lemma omitted {N : ℕ} (m : ℕ) (large : 14-m < H 4 N) :
    ∃ S : Finset ℕ, S ⊆ pool ∧ S.card ≤ m ∧
      ∀ a b, S ⊆ ({a,b} : Finset ℕ) → Attains N a b := by
  by_contra! fail
  apply large.not_ge
  apply csSup_le'
  rintro n ⟨I,D,_,_,g,dim,rfl,h⟩
  obtain ⟨U,num,ok,budget,odd,inj⟩ := reduce (Fintype.equivFinOfCardEq dim).symm g h
  have sub : U.image code ⊆ pool := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have := odd _ hx
    simp only [pool,mem_erase,mem_range,useful,code] at this ⊢
    omega
  by_contra! gt
  have le : (pool \ U.image code).card ≤ m := by
    rw [card_sdiff_of_subset sub,card_image_of_injOn inj,num,show pool.card = 15 by decide]
    omega
  obtain ⟨a,b,inc,not⟩ := fail _ (sdiff_subset) le
  refine not ⟨U,ok,fun x hx => (budget x hx).2,?_⟩
  intro p lo hi na nb
  by_contra! absent
  have none : p ∉ U.image code := by
    intro mem
    obtain ⟨x,hx,e⟩ := mem_image.mp mem
    exact absent x hx e
  have := inc (mem_sdiff.mpr ⟨mem_erase.mpr ⟨lo.ne',mem_range.mpr hi⟩,none⟩)
  simp [na,nb] at this

public theorem two_missing {N : ℕ} {roots : List (ℕ × ℕ)}
    (test : ∀ i j : Fin 16, 0 < i.val → i.val < j.val → covers roots i.val j.val)
    (excluded : ∀ t ∈ roots, ¬ Attains N t.1 t.2) : H 4 N ≤ 12 := by
  by_contra! gt
  obtain ⟨S,sub,le,ok⟩ := omitted 2 gt
  obtain ⟨T,st,tp,num⟩ := exists_subsuperset_card_eq sub le
    (show 2 ≤ pool.card by decide)
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp num
  subst T
  have inside (i) (m : i ∈ ({a,b} : Finset ℕ)) : 0 < i ∧ i < 16 := by
    obtain ⟨h,k⟩ := mem_erase.mp (tp m)
    exact ⟨Nat.pos_of_ne_zero h,mem_range.mp k⟩
  obtain ⟨pa,ha⟩ := inside a (by simp)
  obtain ⟨pb,hb⟩ := inside b (by simp)
  rcases lt_or_gt_of_ne ne with l|l
  · exact orbit (ok a b st) (test ⟨a,ha⟩ ⟨b,hb⟩ pa l) excluded
  rw [pair_comm] at st
  exact orbit (ok b a st) (test ⟨b,hb⟩ ⟨a,ha⟩ pb l) excluded

public theorem one_missing {N : ℕ} {roots : List (ℕ × ℕ)}
    (test : ∀ i : Fin 16, 0 < i.val → covers roots i.val i.val)
    (excluded : ∀ t ∈ roots, ¬ Attains N t.1 t.2) : H 4 N ≤ 13 := by
  by_contra! gt
  obtain ⟨S,sub,le,ok⟩ := omitted 1 gt
  obtain ⟨T,st,tp,num⟩ := exists_subsuperset_card_eq sub le
    (show 1 ≤ pool.card by decide)
  obtain ⟨a,eq⟩ := card_eq_one.mp num
  subst T
  obtain ⟨h,k⟩ := mem_erase.mp (tp (mem_singleton_self a))
  have same : S ⊆ ({a,a} : Finset ℕ) := by simpa using st
  exact orbit (ok a a same) (test ⟨a,mem_range.mp k⟩ (Nat.pos_of_ne_zero h)) excluded

end Graviterra.Four
