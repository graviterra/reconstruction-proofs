module
public import TetraStereo.ClosureJoint
/-! Graviterra · Reconstruct the size of the auxiliary sweep in THREE §2.
Bits stand for labelled vertices. A face is allowed when it contains
none of the chosen minimal nonfaces. No use of a native evaluator. -/
@[expose] public section
namespace Graviterra.JointSweep

def size (d : ℕ) : ℕ := d%2 + (d/2)%2 + (d/4)%2 + (d/8)%2

def antichains : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs =>
    let as := antichains xs
    as ++ ((as.filter fun f => f.all fun y => x &&& y != x && x &&& y != y).map (x :: ·))

def complexes (m : ℕ) : List (List ℕ) :=
  antichains ((List.range (2^m)).filter fun x => 2 ≤ size x)

def words (n h : ℕ) : ℕ :=
  match h with
  | 2 => (n+1)*(n+2)/2 - 1
  | 3 => (n+1)*(n+2)*(n+3)/6 - 1
  | _ => (n+1)*(n+2)*(n+3)*(n+4)/24 - 1

/-- Across all assignments to 3 or 4 on a fixed set d of delayed
vertices, exactly one has no 4. Every isolated vertex adds one extra
star incidence, whose column never needs splitting. -/
def costs (m : ℕ) (f : List ℕ) (d : ℕ) : ℕ × ℕ :=
  if f.any fun e => e &&& d == e then (0,0)
  else
    let present := f.foldl (· ||| ·) 0
    let stars := m-size present
    let n := (f.map size).sum+2*stars
    let slow := (f.map fun e => size (e &&& d)).sum + (size d - size (present &&& d))
    let split := n+(n-stars-slow)
    let trials := 2^(size d)
    let both := fun h => words n h + words split h
    (2*trials,both (if d == 0 then 2 else 3) + (trials-1)*both 4)

def total (xs : List (ℕ × ℕ)) := xs.foldl (fun p q => (p.1+q.1,p.2+q.2)) (0,0)
def sweep (m : ℕ) :=
  let fs := complexes m
  (fs.length,total (fs.flatMap fun f => (List.range (2^m)).map (costs m f)))

theorem coverage :
    sweep 1 = (1,6,60) ∧ sweep 2 = (2,28,1260) ∧ sweep 3 = (9,262,33386) ∧
    sweep 4 = (114,6804,4117630) := by
  decide +kernel

theorem all_cases :
    total (([1,2,3,4].map sweep).map Prod.snd) = (7100,4152336) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coverage
  simp [h₁,h₂,h₃,h₄]
  decide

end Graviterra.JointSweep
