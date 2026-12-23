import Quasigroup.NormalGateEnds

/-! Only the input generators, a membership routine and a bit bound enter the test. Even the final triviality check uses membership in the subgroup of the empty list. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

variable (member : G → List G → Bool)

def defects (T : List G) (g : G) := T.map fun x => ⁅g,x⁆

def obstruction (T : List G) (g : G) : Subgroup G :=
  normalClosure {x | x ∈ defects T g}

def residual (S U : List G) (b : ℕ) :=
  let V := NormalList.compute member S U b
  (NormalList.halt member S b b V).2

def check (S T : List G) (b : ℕ) (g : G) : Bool :=
  (residual member S (defects T g) b).all (fun x => member x [])

variable {member} (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L)

include yes in
theorem zero (U : List G) :
    U.all (fun x => member x []) = true ↔ groupOf U = ⊥ := by
  have nil : groupOf ([] : List G) = ⊥ := by simp [groupOf]
  rw [List.all_eq_true]
  simp only [yes,nil]
  exact ⟨fun h => bot_unique ((closure_le _).mpr (fun x m => h x m)),
    fun h x m => h ▸ (subset_closure m : x ∈ groupOf U)⟩

variable [Finite G] (room : Nat.card G < 2^(b+1)) (gen : groupOf S = ⊤)
include yes room gen

theorem result (U : List G) :
    groupOf (residual member S U b) = derived (normalClosure {x | x ∈ U}) b := by
  let V := NormalList.compute member S U b
  have eq : groupOf V = normalClosure {x | x ∈ U} := (NormalList.exact yes gen b room U).1
  haveI : (groupOf V).Normal := by rw [eq]; infer_instance
  exact (NormalList.halts yes room gen b V).final.trans (congrArg (fun H => derived H b) eq)

theorem correct (T : List G) (g : G) :
    check member S T b g = true ↔ IsSolvable (obstruction T g) := by
  rw [check,zero yes,result yes room gen,ends room]
  rfl

end QIso.NormalGate

