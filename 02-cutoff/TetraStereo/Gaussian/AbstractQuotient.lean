module
public import TetraStereo.Gaussian.AbstractLanes

/-!
# Graviterra · Quotients and saturation of coordinate experiments
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

A quotient test is an arbitrary observed relation containing Z² with
vertical space Z. Every original coordinate experiment saturates to such
a relation. Conversely, every quotient test is represented by an
experiment, taking the two projections of the relation itself.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach
variable {W : Type} [AddCommGroup W] {S : System W} {J : Type}

def duo {V : Type} (x y : J → V) : Bool × J → V := fun a => if a.1 then y a.2 else x a.2

def pair (W : Type) [AddCommGroup W] (J : Type) :
    ((J → W) × (J → W)) →+ (Bool × J → W) where
  toFun z := duo z.1 z.2
  map_zero' := by funext ⟨b,j⟩; cases b <;> rfl
  map_add' _ _ := by funext ⟨b,j⟩; cases b <;> rfl

lemma both (x y : J → W) {Z : AddSubgroup (J → W)} :
    duo x y ∈ parallel Bool Z ↔ x ∈ Z ∧ y ∈ Z := by
  constructor
  · exact fun h => ⟨h false,h true⟩
  rintro ⟨a,b⟩ (_|_)
  · exact a
  exact b

lemma paired (v : Bool × J → W) : duo (slice W false v) (slice W true v) = v := by
  funext ⟨b,j⟩
  cases b <;> rfl

lemma duo_sub (x y a b : J → W) : duo x y - duo a b = duo (x-a) (y-b) := by
  funext ⟨t,j⟩
  cases t <;> rfl

structure Probe (S : System W) where
  J : Type
  [finite : Fintype J]
  Z : AddSubgroup (J → W)
  R : AddSubgroup (Bool × J → W)
  z : (S.D J).old Z
  r : (S.D _).old R
  square : parallel Bool Z ≤ R
  vert : ∀ y, duo 0 y ∈ R ↔ y ∈ Z

attribute [instance] Probe.finite

structure Run (S : System W) where
  I : Type
  J : Type
  [rows : Fintype I]
  [cols : Fintype J]
  P : AddSubgroup (I → W)
  p : (S.D I).old P
  b : J → I
  a : J → I
  Z : AddSubgroup (J → W)
  z : (S.D J).old Z
  lim : Limit (S.R J) (chain P (select W b) (select W a)) Z

attribute [instance] Run.rows Run.cols

namespace Run
variable (d : Run S)

abbrev B := select W d.b
abbrev A := select W d.a
def width := Fintype.card d.J
def sat := d.P.map (select W (duo d.b d.a)) ⊔ parallel Bool d.Z

lemma iff_test (x y : d.J → W) : duo x y ∈ d.sat ↔ test d.P d.B d.A d.Z x y := by
  rw [sat,AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,v,hv,e⟩
    have e' : v = duo (x - d.B w) (y - d.A w) := by
      rw [← duo_sub]
      apply eq_sub_iff_add_eq.mpr
      rw [add_comm]
      have a : duo (d.B w) (d.A w) = select W (duo d.b d.a) w := by
        funext ⟨t,j⟩; cases t <;> rfl
      rw [a,e]
    exact ⟨w,hw,(both _ _).mp (e' ▸ hv)⟩
  rintro ⟨w,hw,h⟩
  refine ⟨_,⟨w,hw,rfl⟩,_,(both _ _).mpr h,?_⟩
  have a : duo (d.B w) (d.A w) = select W (duo d.b d.a) w := by
    funext ⟨t,j⟩; cases t <;> rfl
  rw [← duo_sub,a,add_sub_cancel]

def probe : Probe S where
  J := d.J
  Z := d.Z
  R := d.sat
  z := d.z
  r := (S.D _).join ((S.coord _).project d.p) (S.parallel_old _ d.z)
  square := le_sup_right
  vert y := (d.iff_test _ _).trans (vertical
    (d.lim.invariant ((S.D _).named d.p) (S.coord _).toLinear (S.coord _).toLinear) y)

end Run

namespace Probe
variable (q : Probe S)

abbrev B := slice W (I := q.J) false
abbrev A := slice W (I := q.J) true

lemma step {Z : AddSubgroup (q.J → W)} (h : Z ≤ q.Z) :
    (part q.R q.B Z).map q.A = q.Z := by
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    apply (q.vert _).mp
    have k := q.R.sub_mem hw.1 (q.square ((both _ _).mpr ⟨h hw.2,q.Z.zero_mem⟩))
    have e : w - duo (q.B w) 0 = duo 0 (q.A w) := by
      conv => lhs; lhs; rw [← paired w]
      rw [duo_sub]
      change duo (q.B w - q.B w) (q.A w - 0) = _
      rw [sub_self,sub_zero]
    exact e ▸ k
  intro hy
  exact ⟨duo 0 y,⟨(q.vert _).mpr hy,Z.zero_mem⟩,rfl⟩

lemma reaches (n : ℕ) : chain q.R q.B q.A (n+1) = q.Z := by
  induction n with
  | zero => exact q.step bot_le
  | succ _ ih => exact q.step ih.le

def run : Run S where
  I := Bool × q.J
  J := q.J
  P := q.R
  p := q.r
  b := Prod.mk false
  a := Prod.mk true
  Z := q.Z
  z := q.z
  lim := by
    have g := (S.D _).named q.z
    refine ⟨?_,g,?_,?_⟩
    · rintro (_|n)
      · exact (S.R _).base
      exact (q.reaches n).symm ▸ g
    · rintro (_|n)
      · exact bot_le
      exact (q.reaches n).le
    intro t h
    have a : (S.R _).r (chain q.R q.B q.A 1) ≤ t := h 1
    rwa [q.reaches 0] at a

lemma saturated : q.run.sat = q.R := by
  have e : q.R.map (select W (duo (Prod.mk false) (Prod.mk true))) = q.R := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      have t : select W (duo (Prod.mk false) (Prod.mk true)) w = w := by
        funext ⟨b,j⟩; cases b <;> rfl
      rwa [t]
    intro hv
    exact ⟨v,hv,by funext ⟨b,j⟩; cases b <;> rfl⟩
  change q.R.map (select W (duo (Prod.mk false) (Prod.mk true))) ⊔ parallel Bool q.Z = q.R
  rw [e,sup_eq_left.mpr q.square]

end Probe
end Graviterra.General.Reach
end
