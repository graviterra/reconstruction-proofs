module
public import TetraStereo.InfiniteEndpoints
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
/-! # Graviterra · Simultaneous peeling gives a grading for the limiting mixed program

Michael J Reale, Ph.D. and ChatGPT Astra (AI).
-/
@[expose] public noncomputable section
open Finset
open scoped Classical
open Filter Topology
namespace Graviterra.Capped.Depth.Mixed
variable {I J A B : Type} {P N : J → Set I} {Q L : B → Set A} {p : List ℕ}
variable {d m n : ℕ} {S : Finset I} {h : I → ℕ} {v : J → ℕ}

/-- Reversed levels. A row of grade t is peeled in layer D-t.
A column of grade 0 must eventually be absent from optimal words. -/
structure Graded (P N : J → Set I) (S : Finset I) (p : List ℕ)
    (h : I → ℕ) (v : J → ℕ) : Prop where
  pos : ∀ i ∈ S, 0 < h i
  high : ∀ i ∈ S, h i ≤ p.length
  width : ∀ t, 0 < t → t ≤ p.length →
    (S.filter (fun i => h i = t)).card = p[p.length-t]?.getD 0
  bound : ∀ j, v j ≤ p.length
  safe : ∀ j, v j = p.length ↔ ¬ Harm N S j
  gain : ∀ i ∈ S, ∀ j, i ∈ P j → v j ≤ h i
  loss : ∀ i ∈ S, ∀ j, i ∈ N j → v j < h i
  own : ∀ i ∈ S, ∃ j, v j = h i ∧ i ∈ P j
  back : ∀ j, v j < p.length → ∃ i ∈ S, h i = v j + 1 ∧ i ∈ N j

theorem grade (H : Profile P N S p) : ∃ h v, Graded P N S p h v := by
  induction H with
  | end' =>
    exact ⟨fun _ => 0,fun _ => 0,by simp,by simp,by simp,by simp,by simp [Harm],
      by simp,by simp,by simp,by simp⟩
  | @step S p ne _ ih =>
    obtain ⟨h,v,g⟩ := ih
    let D := p.length+1
    let r := fun i => if i ∈ remain P N S then h i else D
    let w := fun j => if Harm N S j then v j else D
    have inn (i) (hi : i ∈ remain P N S) : r i = h i := ite_eq_left hi
    have out (i) (hi : i ∉ remain P N S) : r i = D := ite_eq_right hi
    have le (j) : v j < D := Nat.lt_succ_of_le (g.bound j)
    have le' (j) : w j ≤ D := by unfold w;split;exact (le _).le;exact le_rfl
    refine ⟨r,w,fun i hi => ?_,fun i hi => ?_,fun t ht he => ?_,le',fun j => ?_,
      fun i hi j hj => ?_,fun i hi j hj => ?_,fun i hi => ?_,fun j hj => ?_⟩
    · unfold r;split
      · exact g.pos _ (by assumption)
      · exact Nat.succ_pos _
    · unfold r;split
      · exact (g.high _ (by assumption)).trans (Nat.le_succ _)
      · exact le_rfl
    · change t ≤ D at he
      rw [List.length_cons]
      rcases he.eq_or_lt with eq|lt
      · subst t
        have e : S.filter (fun i => r i = D) = front P N S := by
          ext i;rw [mem_filter,front,Finset.mem_sdiff]
          by_cases hi : i ∈ remain P N S
          · simp only [hi,inn _ hi,D,(Nat.lt_succ_of_le (g.high _ hi)).ne]
            simp
          · simp [out _ hi,hi]
        rw [e,Nat.sub_self];rfl
      · have e : S.filter (fun i => r i = t) = (remain P N S).filter (fun i => h i = t) := by
          ext i;rw [mem_filter,mem_filter]
          by_cases hi : i ∈ remain P N S
          · simp [sub _ _ _ hi,hi,inn _ hi]
          · simp [out _ hi,hi,lt.ne']
        rw [e,g.width t ht (Nat.le_of_lt_succ lt),
          show p.length+1-t = (p.length-t)+1 by unfold D at lt;omega,List.getElem?_cons_succ]
    · change w j = D ↔ _
      unfold w;by_cases H : Harm N S j <;> simp [H,(le j).ne]
    · by_cases e : i ∈ remain P N S
      · rw [inn _ e,show w j = v j from ite_eq_left ((kept.mp e).2 j hj)]
        exact g.gain i e j hj
      · rw [out _ e];exact le' _
    · rw [show w j = v j from ite_eq_left (show Harm N S j from ⟨i,hi,hj⟩)]
      by_cases e : i ∈ remain P N S
      · rw [inn _ e];exact g.loss i e j hj
      · rw [out _ e];exact le _
    · by_cases e : i ∈ remain P N S
      · obtain ⟨j,he,hj⟩ := g.own i e
        exact ⟨j,by rw [inn _ e,show w j = v j from ite_eq_left ((kept.mp e).2 j hj),he],hj⟩
      obtain ⟨j,hj,hs⟩ := witness (P:=P) (N:=N) (mem_sdiff.mpr ⟨hi,e⟩)
      exact ⟨j,(ite_eq_right hs).trans (out _ e).symm,hj⟩
    · change w j < D at hj
      have he : Harm N S j := by by_contra H; simp [w,H] at hj
      rw [show w j = v j from ite_eq_left he]
      rcases (g.bound j).eq_or_lt with eq|lt
      · have H := (g.safe j).mp eq
        obtain ⟨i,hi,hn⟩ := he
        exact ⟨i,hi,by rw [out _ (fun e => H ⟨i,e,hn⟩),eq],hn⟩
      · obtain ⟨i,hi,e,hn⟩ := g.back j lt
        exact ⟨i,sub _ _ _ hi,(inn _ hi).trans e,hn⟩

end Graviterra.Capped.Depth.Mixed
