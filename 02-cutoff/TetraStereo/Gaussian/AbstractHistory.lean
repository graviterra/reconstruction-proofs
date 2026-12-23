module
public import TetraStereo.Gaussian.AbstractHull

/-!
# Graviterra · Intrinsic output histories
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

Every observation-preserving endomorphism contributes to the hull,
including those with no distinguished graph. Restricting a history to
its first entries and projecting the output commute with this hull.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach.Signal
variable {W : Type} [AddCommGroup W] {S : System W} {I J K : Type}

abbrev Family (W : Type) [AddCommGroup W] (K : Type) := (W →+ W) → AddSubgroup (K → W)

def Preserves (S : System W) (T : W →+ W) :=
  ∀ {I : Type} [Fintype I] {P}, (S.D I).old P → ∀ v ∈ P, diag T I v ∈ P

def trail (T : W →+ W) (y : K → W) (n : ℕ) : K × Fin (n+1) → W :=
  fun p => T^[p.2.val] (y p.1)

def witness (P : AddSubgroup (I → W)) (b a : J → I) : Family W I :=
  fun T => success P (select W b) (select W a) (diag T _)

def response (P : AddSubgroup (I → W)) (b a : J → I) (l : K → I) : Family W K :=
  fun T => (witness P b a T).map (select W l)

def Presents (S : System W) (F : Family W K) :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (P : AddSubgroup (I → W))
    (b a : J → I) (l : K → I), (S.D I).old P ∧ response P b a l = F

variable [Fintype K]

def hull (S : System W) (F : Family W K) (n : ℕ) :=
  close S {v | ∃ T : W →+ W, Preserves S T ∧ ∃ y ∈ F T, trail T y n = v}

def size (S : System W) (F : Family W K) (n : ℕ) := (S.R _).r (hull S F n)
def score (S : System W) (F : Family W K) (U : W →+ W) := (S.R _).r (F U)
def cost (S : System W) (U : W →+ W) (F : Family W K) :=
  ⨆ n : ℕ, size S F n - ((n:ℝ)+1) * score S F U
def net (S : System W) (U X : W →+ W) (F : Family W K) (q : ℝ) :=
  q * (score S F X - score S F U) - cost S U F

variable {T : W →+ W} {F : Family W K} {n : ℕ}

lemma named (c : Decreasing S) (F : Family W K) (n : ℕ) : (S.D _).old (hull S F n) :=
  observed c _

lemma generates (F : Family W K) (t : Preserves S T) {y} (h : y ∈ F T) (n : ℕ) :
    trail T y n ∈ hull S F n := include_set S _ ⟨T,t,y,h,rfl⟩

lemma least_hull {P : AddSubgroup (K × Fin (n+1) → W)} (p : (S.D _).old P)
    (h : ∀ T, Preserves S T → ∀ y ∈ F T, trail T y n ∈ P) :
    hull S F n ≤ P := by
  apply least p
  rintro _ ⟨T,t,y,a,rfl⟩
  exact h T t y a

lemma image_le {D : Type} [Fintype D] (f : D → K × Fin (n+1)) {Q : AddSubgroup (D → W)}
    (q : (S.D _).old Q)
    (h : ∀ T, Preserves S T → ∀ y ∈ F T, select W f (trail T y n) ∈ Q) :
    (hull S F n).map (select W f) ≤ Q :=
  AddSubgroup.map_le_iff_le_comap.mpr (least_hull ((S.coord f).pull q) h)

lemma prefix_eq (c : Decreasing S) (F : Family W K) (n : ℕ) :
    (hull S F (n+1)).map (select W (shorten n)) = hull S F n := by
  refine le_antisymm (image_le _ (named c F n) (fun _ t _ h => generates F t h n)) ?_
  apply least_hull ((S.coord _).project (named c F (n+1)))
  exact fun _ t _ h => ⟨_,generates F t h (n+1),rfl⟩

def shift (n : ℕ) : K × Fin (n+1) → K × Fin (n+2) := fun p => (p.1,p.2.succ)

lemma suffix (c : Decreasing S) (F : Family W K) (n : ℕ) :
    (hull S F (n+1)).map (select W (shift n)) ≤ hull S F n := by
  apply image_le _ (named c F n)
  intro T t y h
  have e : select W (shift n) (trail T y (n+1)) = diag T _ (trail T y n) := by
    funext ⟨j,i⟩
    exact Function.iterate_succ_apply' T i.val (y j)
  rw [e]
  exact t (named c F n) _ (generates F t h n)

def readAt (l : K → I) (n : ℕ) : K × Fin (n+1) → I × Fin (n+1) :=
  fun p => (l p.1,p.2)

lemma readout [Fintype I] (c : Decreasing S)
    (P : AddSubgroup (I → W)) (b a : J → I) (l : K → I) (n : ℕ) :
    (hull S (witness P b a) n).map (select W (readAt l n)) =
      hull S (response P b a l) n := by
  refine le_antisymm (image_le _ (named c _ _) ?_) ?_
  · intro T t y h
    exact generates (response P b a l) t (y := select W l y) ⟨y,h,rfl⟩ n
  apply least_hull ((S.coord _).project (named c _ _))
  rintro T t _ ⟨y,h,rfl⟩
  exact ⟨_,generates (witness P b a) t h n,rfl⟩

end Graviterra.General.Reach.Signal
end
