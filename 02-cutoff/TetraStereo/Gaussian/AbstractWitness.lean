module
public import TetraStereo.Gaussian.AbstractMarginal

/-!
# Graviterra · Accounting for the hidden witnesses
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

The initial hull projects into the original observation. The first
two entries of any longer witness history satisfy the matching equation
by observed coordinate closure. Thus every trajectory accepted by this
history at the reference starts in the original reference kernel.
-/
@[expose] public section
noncomputable section
namespace Graviterra.General.Reach.Signal
variable {W : Type} [AddCommGroup W] {S : System W} {I J K : Type}
  [Fintype I] [Fintype J] [Fintype K] {P : AddSubgroup (I → W)} {X U : W →+ W}

lemma good_witness (t : Mark S X) (p : (S.D I).old P) (b a : J → I) :
    (S.R _).good (witness P b a X) :=
  (S.R _).meet ((S.D _).named p) (t.linear b a).kernel

lemma good_response (t : Mark S X) (p : (S.D I).old P) (b a : J → I) (l : K → I) :
    (S.R _).good (response P b a l X) :=
  (S.coord l).image (good_witness t p b a)

omit [Fintype J] in
lemma inside (p : (S.D I).old P) (b a : J → I) (n : ℕ) :
    (hull S (witness P b a) n).map (sample W (0 : Fin (n+1))) ≤ P :=
  image_le _ p fun _ _ _ h => h.1

omit [Fintype J] in
lemma matched (P : AddSubgroup (I → W)) (b a : J → I) (n : ℕ)
    {v : I × Fin (n+2) → W} (hv : v ∈ hull S (witness P b a) (n+1)) (j : J) :
    v (a j,0) = v (b j,1) := by
  let d := fun _ : Bool => ()
  let f : Bool → I × Fin (n+2) := fun z => if z then (b j,1) else (a j,0)
  have q := (S.coord d).project (S.D Unit).top
  have le : (hull S (witness P b a) (n+1)).map (select W f) ≤
      (⊤ : AddSubgroup (Unit → W)).map (select W d) := by
    apply image_le f q
    intro T _ y h
    have e : select W a y = diag T _ (select W b y) := sub_eq_zero.mp h.2
    refine ⟨fun _ => y (a j),AddSubgroup.mem_top _,?_⟩
    funext z
    cases z
    · rfl
    exact congrFun e j
  obtain ⟨x,_,e⟩ := le ⟨v,hv,rfl⟩
  exact (congrFun e false).symm.trans (congrFun e true)

omit [Fintype J] in
lemma accepted_inside (p : (S.D I).old P) (b a : J → I) (n : ℕ) :
    accepted U n (hull S (witness P b a) (n+1)) ≤ witness P b a U := by
  intro x hx
  have h := (accepted_iff _ _ _ _).mp hx
  refine ⟨inside p b a (n+1) ⟨_,h,rfl⟩,?_⟩
  exact sub_eq_zero.mpr (show select W a x = diag U _ (select W b x) from
    funext fun j => matched (S := S) P b a n h j)

lemma base_upper (c : Decreasing S) (u : Mark S U) (p : (S.D I).old P) (b a : J → I) :
    size S (witness P b a) 0 ≤
      (S.R _).r (P.map (select W b)) + score S (witness P b a) U := by
  let F := witness P b a
  let R := (hull S F 0).map (sample W (0 : Fin 1))
  let M := select W a - (diag U _).comp (select W b)
  let D := P.map (select W b)
  have r : (S.D _).old R := (S.coord _).project (named c _ _)
  have d : (S.D _).old D := (S.coord _).project p
  have le : R ≤ P := inside p b a 0
  have next : R.map (select W a) ≤ D := by
    rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    have m : (hull S F 0).map (select W (fun j => (a j,(0 : Fin 1)))) ≤ D := by
      apply image_le _ d
      intro T t y h
      have e : select W a y = diag T _ (select W b y) := sub_eq_zero.mp h.2
      exact e.symm ▸ (show diag T _ (select W b y) ∈ D from t d _ ⟨y,h.1,rfl⟩)
    exact m ⟨v,hv,rfl⟩
  have img : R.map M ≤ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact D.sub_mem (next ⟨x,hx,rfl⟩) (u.preserve d _ ⟨x,le hx,rfl⟩)
  have t : size S F 0 = (S.R _).r R := by
    apply (S.coord _).toLinear.injective ((S.D _).named (named c F _))
    intro v _ w _ e
    funext ⟨i,k⟩
    obtain rfl : k = 0 := by omega
    exact congrFun e i
  have l := u.linear b a
  have h := (S.D _).named r
  exact t.le.trans ((l.nullity h).le.trans (add_le_add
    ((S.R _).mono (l.image h) ((S.D _).named d) img)
    ((S.R _).mono ((S.R _).meet h l.kernel) (good_witness u p b a)
      (inf_le_inf le le_rfl))))

lemma total (c : Decreasing S) (u : Mark S U) (p : (S.D I).old P) (b a : J → I) (n : ℕ) :
    size S (witness P b a) n ≤
      (S.R _).r (P.map (select W b)) + ((n:ℝ)+1)*score S (witness P b a) U := by
  induction n with
  | zero => simpa using base_upper c u p b a
  | succ n ih =>
    have g := (S.R _).meet ((S.D _).named (named c (witness P b a) (n+1)))
      (S.parallel_rank I (u.named n)).1
    have h := (S.R _).mono ((S.coord (pos 0)).image g)
      (good_witness u p b a) (accepted_inside p b a n)
    rw [split c _ n,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact add_le_add ih ((marginal_upper c u _ _).trans h)

#print axioms total
end Graviterra.General.Reach.Signal
end
