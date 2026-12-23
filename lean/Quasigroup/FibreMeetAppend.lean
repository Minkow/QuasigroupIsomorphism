import Quasigroup.AxisLiftProduct

/-! Concatenating lists of axes models a product of matrix groups. The register and group equivalences place the head in the same component. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeet
open Short Schreier Glue Equiv Carry AxisLift Factors
universe u
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 350000

variable {l m : List Axis.{u}}

def splitT : ∀ l m : List Axis.{u}, (space (l++m)).T ≃* (space l).T × (space m).T
  | [],m =>
    { toFun := fun x => (PUnit.unit,x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  | a::l,m =>
    { toFun := fun x => (((splitT l m x.1).1,x.2),(splitT l m x.1).2)
      invFun := fun y => ((splitT l m).symm (y.1.1,y.2),y.1.2)
      left_inv := fun x => Prod.ext ((splitT l m).symm_apply_apply x.1) rfl
      right_inv := fun y => by
        dsimp
        rw [MulEquiv.apply_symm_apply]
        rfl
      map_mul' := fun x y => by
        change (((splitT l m (x.1*y.1)).1,x.2*y.2),(splitT l m (x.1*y.1)).2) = _
        rw [map_mul]
        rfl }

def splitR : ∀ l m : List Axis.{u}, Register (l++m) ≃ Register l × Register m
  | [],m =>
    { toFun := fun x => (PUnit.unit,x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  | a::l,m =>
    { toFun := fun x => (((splitR l m x.1).1,x.2),(splitR l m x.1).2)
      invFun := fun y => ((splitR l m).symm (y.1.1,y.2),y.1.2)
      left_inv := fun x => Prod.ext ((splitR l m).symm_apply_apply x.1) rfl
      right_inv := fun y => by
        dsimp
        rw [Equiv.apply_symm_apply]
        rfl }

theorem action (l m : List Axis.{u}) (g : (space (l++m)).T) (x : Register (l++m)) :
    splitR l m (evaluate (l++m) g x) =
    Prod.map (evaluate l (splitT l m g).1) (evaluate m (splitT l m g).2) (splitR l m x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h := ih g.1 x.1
    have p := congrArg Prod.fst h
    have q := congrArg Prod.snd h
    apply Prod.ext
    · apply Prod.ext
      · exact p
      rfl
    exact q

end QIso.FibreMeet

