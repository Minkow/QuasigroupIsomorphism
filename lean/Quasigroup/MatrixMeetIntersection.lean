import Quasigroup.MatrixMeetScan
import Quasigroup.MatrixMeetRectangle

/-! The final projection retains the first component. The output is compressed once more, including in the case of zero coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
open Wiring
variable {I : Type v} (A : I → Axis.{u})
attribute [local instance] double
variable {d : ℕ}
variable [Fintype I] (T : ∀ i, Solver (A i))

variable (s t : State (Changes A))

def joined := scan A T Finset.univ.toList (rectangle s t)

def intersect := Soluble.shrink (Wiring.member A)
  (Sims.push (MonoidHom.fst _ _) (joined A T s t).1)

theorem joined_iff (g : Both A) :
    (reply (joined A T s t).1).denotes g ↔
      ((reply s).denotes g.1 ∧ (reply t).denotes g.2) ∧ g.1 = g.2 := by
  rw [joined,valid A T _ (fun i => by simp),rectangle_iff]

theorem correct : (reply (intersect A T s t)).Correct
    (fun g => (reply s).denotes g ∧ (reply t).denotes g) := by
  intro g
  rw [intersect,Soluble.shrink_eq (member_iff A),Sims.push_iff]
  constructor
  · intro h
    exact ⟨(g,g),(joined_iff A T s t _).mpr ⟨h,rfl⟩,rfl⟩
  rintro ⟨q,h,rfl⟩
  obtain ⟨⟨a,b⟩,e⟩ := (joined_iff A T s t _).mp h
  refine ⟨a,?_⟩
  change (reply t).denotes q.1
  rw [e]
  exact b

theorem bound : (joined A T s t).2 ≤ ∑ i, (Nat.card (A i).V)^10 := by
  simpa only [Finset.sum_map_toList] using
    scan_cost A T Finset.univ.toList (rectangle s t)

theorem total (v : Nat.card (Tuple A) ≤ 2^d) :
    (joined A T s t).2 ≤ Fintype.card I * 2^(10*d) := by
  refine (bound A T s t).trans ?_
  rw [Nat.mul_comm 10,pow_mul,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left ((slot_size A i).trans v) _

theorem short (v : Nat.card (Tuple A) ≤ 2^d) {u : Changes A} {L : List (Changes A)}
    (h : intersect A T s t = some (u,L)) : L.length ≤ d^2 :=
  Wiring.short A _ v h

end QIso.MatrixMeet

