import Quasigroup.FibreLedgerPrice

/-! Two separate inequalities are essential. An upper call at a proper split has nontrivial active product, so it always returns a short list. The trivial ready call may simply echo its input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
open FibreAction FibreDrive
variable {M d per : ℕ}
structure Trace (t : Input C X n k) (M per : ℕ) (phase : Bool) extends Log C phase where
  cost : ℕ
  links : ℕ
  paidLinks : links ≤ nodes * per
  short : ∀ d, Room C n d → (phase = true → C.activeSize = 1 →
    t.keys.length ≤ d + n*n^k) → FibreLift.width state ≤ d + n*n^k
  paidTables : ∀ d, Room C n d → t.keys.length ≤ d + 2*(n*n^k) →
    cost ≤ nodes * allowance n k M d

variable {t} (z : Trace t M per true) (u : Room C n d)

theorem Trace.proper (z : Trace t M per true) (h : 1 < C.activeSize) (r : Room C n d) :
    FibreLift.width z.state ≤ d + n*n^k := z.short d r (by omega)

theorem Trace.enter (z : Trace t M per false) (r : Room C n d) :
    FibreLift.width z.state ≤ d + n*n^k := z.short d r (by simp)

theorem sent {G H : Type*} [Group G] [Group H] (f : G →* H) (r : H) (s : State G) :
    FibreLift.width (send f r s) = FibreLift.width s := by
  rcases s with _ | ⟨g,L⟩
  · rfl
  exact List.length_map f

theorem next {x y l a : ℕ} (h : x ≤ a) (q : y ≤ l*a) : x+y ≤ (l+1)*a := by
  rw [Nat.succ_mul,add_comm x]
  exact Nat.add_le_add q h
end QIso.FibreLedger

