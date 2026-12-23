module
public import TetraStereo.Gaussian.AbstractEdges

/-!
# Graviterra · Cost of shortening quotient paths
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The prefix rank starts at most at the domain rank. At every extension
the new final entry injects its kernel into the vertical space.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {S : System W} {X : W →+ W} {J : Type}

def truncateTo (n k : ℕ) : J × Fin (k+1) → J × Fin (n+2) :=
  fun z => (z.1, ⟨min z.2.val (n+1),by omega⟩)
def shorten (k : ℕ) : J × Fin (k+1) → J × Fin (k+2) :=
  fun z => (z.1,z.2.castSucc)

namespace Probe
variable (q : Probe S) (n : ℕ)

def segments (k : ℕ) := (q.paths n).map (select W (truncateTo n k))

def cost (k : ℕ) := (S.R _).r (q.segments n k)

lemma old_segments (k : ℕ) : (S.D _).old (q.segments n k) :=
  (S.coord _).project (q.old_paths n)

lemma start : q.cost n 0 ≤ (S.R q.J).r q.inputs := by
  let f := pos (J := q.J) (0 : Fin 1)
  have h : Set.InjOn (select W f) (q.segments n 0 : Set (q.J × Fin 1 → W)) := by
    intro v _ w _ e
    funext ⟨j,i⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrFun e j
  have b : (q.segments n 0).map (select W f) ≤ q.inputs := by
    rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact (q.inputs_iff _).mpr ⟨_,q.adj n hw 0⟩
  have a := (S.D _).named (q.old_segments n 0)
  exact ((S.coord f).toLinear.injective a h).le.trans
    ((S.R _).mono ((S.coord f).image a) ((S.coord _).image ((S.D _).named q.r)) b)

lemma shorter (k : ℕ) :
    (q.segments n (k+1)).map (select W (shorten k)) = q.segments n k := by
  ext v
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨_,hw,rfl⟩
  rintro ⟨w,hw,rfl⟩
  exact ⟨_,⟨w,hw,rfl⟩,rfl⟩

lemma extended {k : ℕ} (h : k ≤ n) :
    q.cost n (k+1) ≤ q.cost n k + (S.R _).r q.Z := by
  let R := S.R (q.J × Fin (k+2))
  let f := pos (J := q.J) (Fin.last (k+1))
  let B := select W (shorten k (J := q.J))
  let P := q.segments n (k+1) ⊓ B.ker
  have a := (S.D _).named (q.old_segments n (k+1))
  have p : R.good P := R.meet a (S.coord _).kernel
  have inj : Set.InjOn (select W f) (P : Set (q.J × Fin (k+2) → W)) := by
    intro v hv w hw e
    funext ⟨j,i⟩
    refine Fin.lastCases ?_ (fun l => ?_) i
    · exact congrFun e j
    have t : B v = B w := (show B v = 0 from hv.2).trans (show B w = 0 from hw.2).symm
    exact congrFun t (j,l)
  have sub : P.map (select W f) ≤ q.Z := by
    rintro _ ⟨v,⟨⟨w,hw,rfl⟩,et⟩,rfl⟩
    let i : Fin (n+1) := ⟨k,by omega⟩
    have first : sample W i.castSucc w = 0 := by
      funext j
      have e := congrFun (show B (select W (truncateTo n (k+1)) w) = 0 from et)
        (j,Fin.last k)
      change w (j,⟨min k (n+1),_⟩) = 0 at e
      have b : (⟨min k (n+1),by omega⟩ : Fin (n+2)) = i.castSucc :=
        Fin.ext (min_eq_left (by omega))
      rw [b] at e
      exact e
    have last : select W f (select W (truncateTo n (k+1)) w) = sample W i.succ w := by
      funext j
      change w (j,⟨min (k+1) (n+1),_⟩) = w (j,i.succ)
      have b : (⟨min (k+1) (n+1),by omega⟩ : Fin (n+2)) = i.succ :=
        Fin.ext (min_eq_left (by omega))
      rw [b]
    rw [last]
    apply (q.vert _).mp
    rw [← first]
    exact q.adj n hw i
  have d : R.r P ≤ (S.R _).r q.Z := ((S.coord f).toLinear.injective p inj).le.trans
    ((S.R _).mono ((S.coord f).image p) ((S.D _).named q.z) sub)
  have y := (S.coord (shorten k)).nullity a
  rw [q.shorter n k] at y
  exact y.le.trans (add_le_add le_rfl d)

lemma finished : q.segments n (n+1) = q.paths n := by
  have eq (v : q.J × Fin (n+2) → W) : select W (truncateTo n (n+1)) v = v := by
    funext ⟨j,i⟩
    change v (j,⟨min i.val (n+1),_⟩) = v (j,i)
    have e : (⟨min i.val (n+1),by omega⟩ : Fin (n+2)) = i := Fin.ext (min_eq_left (by omega))
    rw [e]
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    rwa [eq]
  exact fun hv => ⟨_,hv,eq _⟩

lemma final_cost (t : Mark S X) :
    q.cost n (n+1) = (t.width n q.J).r (rows (q.paths n)) := by
  change (S.R _).r (q.segments n (n+1)) = (S.R _).r (flat (rows (q.paths n)))
  rw [q.finished,flat_rows]

lemma previous_cost (t : Mark S X) :
    q.cost n n = (t.width n q.J).r (rows (q.paths n)) -
      (t.width n q.J).hits (t.columns.L n).K (rows (q.paths n)) := by
  have a := (S.coord (shorten n)).nullity ((S.D _).named (q.old_paths n))
  have b := q.shorter n n
  rw [q.finished n] at b
  rw [b] at a
  have e : parallel q.J (front W n).ker = (select W (shorten n (J := q.J))).ker := by
    ext v
    constructor
    · intro h
      change select W (shorten n) v = 0
      funext ⟨j,i⟩
      exact congrFun (show front W n (slice W j v) = 0 from h j) i
    intro h j
    change front W n (slice W j v) = 0
    funext i
    exact congrFun (show select W (shorten n) v = 0 from h) (j,i)
  change q.cost n n = (S.R _).r (flat (rows (q.paths n))) -
    (S.R _).r (flat (rows (q.paths n ⊓ parallel q.J (front W n).ker)))
  rw [flat_rows,flat_rows,e]
  exact eq_sub_iff_add_eq.mpr a.symm
end Probe
end Graviterra.General.Reach
end
