import Quasigroup.FibreMeetDiagonal
import Quasigroup.StateImage

/-! A charged intersection operation with arbitrary generator lists. Its implementation projects the equality comparison back along the first coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeet
open Short Schreier Glue Equiv Sweep BatchWalk FibreAction
universe u
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 350000

structure Result (G : Type u) [Group G] (b : ℝ) where
  state : State G
  spent : ℕ
  paid : (spent:ℝ) ≤ b

structure Solver (G : Type u) [Group G] (b : ℝ) where
  run : State G → State G → Result G b
  ok : ∀ s t, (reply (run s t).state).Correct (fun g => Has s g ∧ Has t g)

variable (A : Board G) (a : Access (G × G) n c ε)
    (cap : A.degree^2 ≤ NameBoard.limit n ε)

def compare (s t : State G) : NameBoard.Response
    (wants (motion A (MatrixMeet.rectangle s t)) (paintEq A) (paintEq A)) n c ε := by
  letI := Fintype.ofFinite A.X
  have h : Nat.card (A.X × A.X) ≤ NameBoard.limit n ε := by
    rw [Nat.card_prod,←sq]
    exact cap
  exact paint a (motion A (MatrixMeet.rectangle s t)) h (paintEq A) (paintEq A)

def solver (faithful : A.Based) : Solver G (NameBoard.budget n c ε) where
  run s t := ⟨Sims.push (MonoidHom.fst _ _) (compare A a cap s t).state,
    (compare A a cap s t).spent,(compare A a cap s t).paid⟩
  ok s t := by
    intro g
    change Has s g ∧ Has t g ↔ (reply (Sims.push (MonoidHom.fst _ _)
      (compare A a cap s t).state)).denotes g
    rw [Sims.push_iff]
    constructor
    · intro h
      exact ⟨(g,g),((compare A a cap s t).correct _).mp
        ((equal A faithful _ _).mpr ⟨(MatrixMeet.rectangle_iff s t _).mpr h,rfl⟩),rfl⟩
    · rintro ⟨⟨g,h⟩,p,rfl⟩
      obtain ⟨r,e⟩ := (equal A faithful _ _).mp (((compare A a cap s t).correct _).mpr p)
      obtain rfl : g = h := e
      exact (MatrixMeet.rectangle_iff s t _).mp r

end QIso.FibreMeet

