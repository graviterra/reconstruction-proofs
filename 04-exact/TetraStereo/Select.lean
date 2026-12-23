module
public import TetraStereo.Perm

/-!
# Graviterra · A primitive, symmetry-reduced path selection rule
Michael J Reale, Ph.D. and ChatGPT Astra (AI)

For every feasible prefix and required parity we choose the greatest possible
next primitive representative. A symmetry fixing the earlier points and
preserving that parity can never increase its first moved point.
-/

@[expose] public section
namespace Graviterra.Four

def zeroQ : Q := ⟨0,0,0,0⟩

def Lex (x y : Q) : Prop := x.a < y.a ∨ x.a = y.a ∧ (x.b < y.b ∨ x.b = y.b ∧ (x.c < y.c ∨ x.c = y.c ∧ x.d < y.d))

def Hit (f : List Q → ℕ → Q) (s : List Q) : List Q → Prop
  | [] => True
  | x::xs => f s (code x) = x ∧ Hit f (x::s) xs

namespace PathSelection
open Finset
open scoped Classical

variable {N a b : ℕ} {U : Finset Q}

private def Valid (a b p : ℕ) := 0 < p ∧ p < 16 ∧ p ≠ a ∧ p ≠ b
private def Pr (x : Q) := ∀ k y, 1 < k → x ≠ times k y
private def Seen (U : Finset Q) (s : List Q) :=
  ∀ x ∈ s, x ≠ zeroQ → x ∈ U ∧ Pr x
private def Extends (N a b : ℕ) (s : List Q) :=
  ∃ U, Ready N a b U ∧ Seen U s

private theorem scaled {x y : Q} {k p : ℕ} (kp : 1 < k)
    (eq : x = times k y) (xp : code x = p) (pos : 0 < p) :
    code y = p ∧ wt y < wt x := by
  subst x
  have odd : k % 2 = 1 := by
    by_contra bad
    have even : k % 2 = 0 := by omega
    simp [code,times,Nat.mul_mod,even] at xp
    omega
  have c : code y = p := by simpa [code,times,Nat.mul_mod,odd] using xp
  have h : 0 < wt y := by unfold wt; unfold code at c; omega
  have size : wt (times k y) = k * wt y := by simp only [wt,times,Nat.mul_add]
  exact ⟨c,size.symm ▸ (show wt y < k * wt y by simpa using Nat.mul_lt_mul_of_pos_right kp h)⟩

private theorem reduce_one {x y : Q} {k : ℕ}
    (r : Ready N a b U) (hx : x ∈ U) (kp : 1 < k) (eq : x = times k y)
    (c : code y = code x) (lt : wt y < wt x) :
    Ready N a b (insert y (U.erase x)) := by
  obtain ⟨ok,cap,live⟩ := r
  refine ⟨?_,?_,?_⟩
  · intro t pos limit
    obtain ⟨f,neg,add,mul,nn,strict⟩ := ok t pos limit
    have kpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have fm : f x = (k:ℝ) * f y := by rw [eq,mul]
    have py : 0 ≤ f y := by
      by_contra! ny
      exact (nn _ hx).not_gt (fm.trans_lt (mul_neg_of_pos_of_neg kpos ny))
    have pair (z) (hz : z ∈ U.erase x) : 0 < f y + f z := by
      obtain ⟨ne,hz⟩ := mem_erase.mp hz
      by_contra! le
      have zy : f y = 0 := by linarith [nn _ hz]
      have ex := strict _ hx _ hz ne.symm
      rw [fm,zy,mul_zero] at ex
      linarith
    refine ⟨f,neg,add,mul,?_,?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl|h
      · exact py
      exact nn _ (mem_of_mem_erase h)
    intro v hv w hw ne
    rcases mem_insert.mp hv with hv|h <;> rcases mem_insert.mp hw with hw|g
    · exact (ne (hv.trans hw.symm)).elim
    · rw [hv]; exact pair _ g
    · rw [hw,add_comm]; exact pair _ h
    exact strict _ (mem_of_mem_erase h) _ (mem_of_mem_erase g) ne
  · intro z hz
    rcases mem_insert.mp hz with e|e
    · rw [e]; exact lt.le.trans (cap _ hx)
    exact cap _ (mem_of_mem_erase e)
  intro p lo hi na nb
  obtain ⟨z,hz,hp⟩ := live p lo hi na nb
  by_cases e : z = x
  · subst z; exact ⟨y,mem_insert_self ..,c.trans hp⟩
  exact ⟨z,mem_insert_of_mem (mem_erase.mpr ⟨e,hz⟩),hp⟩

private theorem extend {s : List Q} {p : ℕ} (valid : Valid a b p)
    (feas : Extends N a b s) :
    ∃ x, code x = p ∧ wt x ≤ N ∧ Extends N a b (x::s) := by
  obtain ⟨U,h,seen⟩ := feas
  obtain ⟨x,hx,xp⟩ := h.2.2 _ valid.1 valid.2.1 valid.2.2.1 valid.2.2.2
  induction x using (measure wt).wf.induction generalizing U with
  | h x ih =>
    by_cases prim : Pr x
    · refine ⟨x,xp,h.2.1 x hx,U,h,?_⟩
      intro z hz nz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact ⟨hx,prim⟩
      exact seen z mem nz
    unfold Pr at prim
    push Not at prim
    obtain ⟨k,y,kp,e⟩ := prim
    obtain ⟨c,lt⟩ := scaled kp e xp valid.1
    have small := reduce_one h hx kp e (c.trans xp.symm) lt
    have keep : Seen (insert y (U.erase x)) s := by
      intro z hz nz
      obtain ⟨m,pr⟩ := seen z hz nz
      have ne : z ≠ x := fun r => pr k y kp (r.trans e)
      exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,m⟩),pr⟩
    exact ih y lt _ small keep (mem_insert_self ..) c

private theorem best {P : Q → Prop} (ex : ∃ x, P x)
    (measure : Q → ℕ) (bound : ∀ x, P x → measure x ≤ N) :
    ∃ x, P x ∧ ∀ y, P y → measure y ≤ measure x := by
  induction N with
  | zero =>
    obtain ⟨x,hx⟩ := ex
    exact ⟨x,hx,fun y hy => (bound y hy).trans (Nat.zero_le _)⟩
  | succ N ih =>
    by_cases atTop : ∃ x, P x ∧ measure x = N+1
    · obtain ⟨x,hx,e⟩ := atTop
      exact ⟨x,hx,fun y hy => (bound y hy).trans_eq e.symm⟩
    apply ih
    intro y hy
    exact Nat.le_of_lt_succ ((bound y hy).lt_of_ne (fun e => atTop ⟨y,hy,e⟩))

private theorem greatest {P : Q → Prop} (ex : ∃ x, P x) (bounded : ∀ x, P x → wt x ≤ N) :
    ∃ x, P x ∧ ∀ y, P y → ¬ Lex x y := by
  have box (x) (hx : P x) : x.a ≤ N ∧ x.b ≤ N ∧ x.c ≤ N ∧ x.d ≤ N := by
    have t := bounded x hx
    unfold wt at t
    omega
  obtain ⟨u,hu,ma⟩ := best ex Q.a (fun x hx => (box x hx).1)
  obtain ⟨v,hv,mb⟩ := best (P := fun x => P x ∧ x.a = u.a) ⟨u,hu,rfl⟩ Q.b
    (fun x hx => (box x hx.1).2.1)
  obtain ⟨w,hw,mc⟩ := best (P := fun x => (P x ∧ x.a = u.a) ∧ x.b = v.b)
    ⟨v,hv,rfl⟩ Q.c (fun x hx => (box x hx.1.1).2.2.1)
  obtain ⟨x,hx,md⟩ := best (P := fun x => ((P x ∧ x.a = u.a) ∧ x.b = v.b) ∧ x.c = w.c)
    ⟨w,hw,rfl⟩ Q.d (fun x hx => (box x hx.1.1.1).2.2.2)
  refine ⟨x,hx.1.1.1,?_⟩
  intro y hy h
  rcases h with less|⟨ae,h⟩
  · exact less.not_ge ((ma y hy).trans_eq hx.1.1.2.symm)
  have ya := ae.symm.trans hx.1.1.2
  rcases h with less|⟨be,h⟩
  · exact less.not_ge ((mb y ⟨hy,ya⟩).trans_eq hx.1.2.symm)
  have yb := be.symm.trans hx.1.2
  rcases h with less|⟨ce,less⟩
  · exact less.not_ge ((mc y ⟨⟨hy,ya⟩,yb⟩).trans_eq hx.2.symm)
  exact less.not_ge (md y ⟨⟨⟨hy,ya⟩,yb⟩,ce.symm.trans hx.2⟩)

private def Rule (N a b : ℕ) (s : List Q) (p : ℕ) (x : Q) :=
  (¬ Valid a b p → x = zeroQ) ∧
  (Valid a b p → code x = p ∧ wt x ≤ N ∧ (Extends N a b s →
    Extends N a b (x::s) ∧
    ∀ y, code y = p → wt y ≤ N → Extends N a b (y::s) → ¬ Lex x y))

private lemma rule_exists (h : Attains N a b) (s : List Q) (p : ℕ) :
    ∃ x, Rule N a b s p x := by
  by_cases v : Valid a b p
  · by_cases feasible : Extends N a b s
    · obtain ⟨x,⟨xp,bound,good⟩,high⟩ :=
        greatest (extend v feasible) (fun _ hx => hx.2.1)
      exact ⟨x,fun nv => (nv v).elim, fun _ => ⟨xp,bound,
        fun _ => ⟨good,fun y yp cy fy => high y ⟨yp,cy,fy⟩⟩⟩⟩
    obtain ⟨U,_,cap,live⟩ := h
    obtain ⟨x,hx,e⟩ := live p v.1 v.2.1 v.2.2.1 v.2.2.2
    exact ⟨x,fun nv => (nv v).elim, fun _ => ⟨e,cap x hx,fun f => (feasible f).elim⟩⟩
  exact ⟨zeroQ,fun _ => rfl, fun t => (v t).elim⟩

private theorem back (s : List ℕ) (x : Q) : moved s.reverse (moved s x) = x := by
  induction s with
  | nil => rfl
  | cons n s ih =>
    have flip2 (v : Q) : flip n (flip n v) = v := by
      simp only [flip]
      split_ifs <;> rfl
    rw [List.reverse_cons]
    simp only [moved,List.foldr_append,List.foldr_cons,List.foldr_nil,flip2]
    exact ih

private theorem scaled_move (s : List ℕ) (k : ℕ) (x : Q) :
    moved s (times k x) = times k (moved s x) := by
  induction s with
  | nil => rfl
  | cons n s ih =>
    change flip n (moved s (times k x)) = times k (flip n (moved s x))
    rw [ih]
    simp only [flip]
    split_ifs <;> rfl

private theorem primitive_move (s : List ℕ) {x : Q} (p : Pr x) : Pr (moved s x) := by
  intro k y hk eq
  apply p k (moved s.reverse y) hk
  rw [← scaled_move,← eq,back]

variable {f : List Q → ℕ → Q} {s xs : List Q}

private theorem step {x : Q} (rule : ∀ s p, Rule N a b s p (f s p))
    (good : Extends N a b s) (e : f s (code x) = x) : Extends N a b (x::s) := by
  by_cases v : Valid a b (code x)
  · have h := ((rule s _).2 v).2.2 good
    rw [e] at h
    exact h.1
  have ez := e.symm.trans ((rule s _).1 v)
  obtain ⟨U,ready,prior⟩ := good
  refine ⟨U,ready,?_⟩
  intro y hy nz
  rcases List.mem_cons.mp hy with rfl|h
  · exact (nz ez).elim
  exact prior y h nz

private theorem compatible (rule : ∀ s p, Rule N a b s p (f s p))
    (good : Extends N a b s) (hit : Hit f s xs) :
    ∃ U, Ready N a b U ∧ Seen U s ∧ Seen U xs := by
  induction xs generalizing s with
  | nil =>
    obtain ⟨U,r,h⟩ := good
    exact ⟨U,r,h,by simp [Seen]⟩
  | cons x xs ih =>
    rw [Hit] at hit
    obtain ⟨U,r,prior,later⟩ := ih (step rule good hit.1) hit.2
    refine ⟨U,r,fun z hz => prior z (List.mem_cons_of_mem _ hz),?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|mem
    · exact prior y (by simp)
    exact later y mem

private theorem first (rule : ∀ s p, Rule N a b s p (f s p))
    (good : Extends N a b s) (hit : Hit f s xs) (ha : a < 16) (hb : b < 16)
    (r : List ℕ) (ab : (moved r (digit a) = digit a ∧ moved r (digit b) = digit b) ∨
      (moved r (digit a) = digit b ∧ moved r (digit b) = digit a)) (x : Q)
    (hx : x ∈ xs) (same : code (moved r x) = code x)
    (fixed : ∀ y ∈ s, moved r y = y)
    (fix : ∀ y ∈ xs, y ≠ x → moved r y = y) : ¬ Lex x (moved r x) := by
  induction xs generalizing s with
  | nil => simp at hx
  | cons y ys ih =>
    rw [Hit] at hit
    by_cases e : y = x
    · subst y
      have zero : moved r zeroQ = zeroQ := by
        have h := scaled_move r 0 zeroQ
        simpa [times,zeroQ] using h
      by_cases v : Valid a b (code x)
      · have h := ((rule s _).2 v).2.2 good
        rw [hit.1] at h
        obtain ⟨⟨U,ready,prev⟩,maximal⟩ := h
        have nz : x ≠ zeroQ := by
          intro z
          exact (Nat.ne_of_gt v.1) (by rw [z]; rfl)
        obtain ⟨mem,p⟩ := prev x (by simp) nz
        have m := moved_ready ready r ab ha hb
        have member : moved r x ∈ U.image (moved r) := mem_image_of_mem _ mem
        refine maximal _ same (m.2.1 _ member) ⟨_,m,?_⟩
        intro z hz ne
        rcases List.mem_cons.mp hz with hz|hz
        · rw [hz]
          exact ⟨member,primitive_move r p⟩
        obtain ⟨zmem,zp⟩ := prev z (List.mem_cons_of_mem _ hz) ne
        exact ⟨mem_image.mpr ⟨z,zmem,fixed z hz⟩,zp⟩
      have eq := hit.1.symm.trans ((rule s _).1 v)
      rw [eq,zero]
      simp [Lex]
    refine ih (step rule good hit.1) hit.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm e)) ?_
      (fun z h => fix z (List.mem_cons_of_mem _ h))
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact fix z (by simp) e
    exact fixed z mem

end PathSelection
open PathSelection

theorem select_path {N a b : ℕ} (h : Attains N a b) (ha : a < 16) (hb : b < 16) :
    ∃ f : List Q → ℕ → Q, (∀ s, f s 0 = zeroQ) ∧
      (∀ s p, 0 < p → p < 16 → p ≠ a → p ≠ b → code (f s p) = p ∧ wt (f s p) ≤ N) ∧
      (∀ xs, Hit f [] xs → ∃ U, Ready N a b U ∧ ∀ x ∈ xs, x ≠ zeroQ → x ∈ U ∧ ∀ k y, 1 < k → x ≠ times k y) ∧
      (∀ xs, Hit f [] xs → ∀ r, ((moved r (digit a) = digit a ∧ moved r (digit b) = digit b) ∨
        (moved r (digit a) = digit b ∧ moved r (digit b) = digit a)) → ∀ x ∈ xs,
        code (moved r x) = code x → (∀ y ∈ xs, y ≠ x → moved r y = y) → ¬ Lex x (moved r x)) := by
  choose f rule using rule_exists h
  have start : Extends N a b [] := by
    obtain ⟨U,hu⟩ := h
    exact ⟨U,hu,by simp [Seen]⟩
  refine ⟨f,fun s => (rule s 0).1 (fun v => (Nat.lt_irrefl 0) v.1),?_,?_,?_⟩
  · intro s p lo hi na nb
    have r := (rule s p).2 ⟨lo,hi,na,nb⟩
    exact ⟨r.1,r.2.1⟩
  · intro xs hit
    obtain ⟨U,hU,_,allSeen⟩ := compatible rule start hit
    exact ⟨U,hU,allSeen⟩
  intro xs hit r ab x hx eq fix
  exact first rule start hit ha hb r ab x hx eq (by simp) fix

#print axioms select_path
end Graviterra.Four

