import Quasigroup.CentralDrop
import Mathlib.Algebra.Group.Hom.End

/-! Conjugation and invariant subgroups of the underlying additive
group. Scalar extension and an irreducible decomposition are unnecessary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

abbrev Rep (G M : Type*) [Group G] [AddCommGroup M] := G →* (End M)ˣ

def act (ρ : Rep G M) : G →* End M := (Units.coeHom (End M)).comp ρ

variable (ρ : Rep G M)

theorem act_iff (g : G) : act ρ g = 1 ↔ g ∈ ρ.ker := by
  rw [MonoidHom.mem_ker,Units.ext_iff]
  rfl

theorem act_mul (x y : G) (v : M) : act ρ (x*y) v = act ρ x (act ρ y v) := by
  rw [map_mul]; rfl

theorem act_cancel (x : G) (v : M) : act ρ x (act ρ x⁻¹ v) = v := by
  rw [←act_mul,mul_inv_cancel,map_one,AddMonoid.End.one_apply]

def conjMap : G →* End (End M) where
  toFun g := AddMonoidHom.mk' (fun X => act ρ g*X*act ρ g⁻¹) (fun X Y => by
    dsimp only
    rw [mul_add,add_mul])
  map_one' := by
    apply AddMonoidHom.ext
    intro X
    change act ρ 1*X*act ρ (1:G)⁻¹ = X
    rw [inv_one,map_one,one_mul,mul_one]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro X
    change act ρ (g*h)*X*act ρ (g*h)⁻¹ =
      act ρ g*(act ρ h*X*act ρ h⁻¹)*act ρ g⁻¹
    simp only [map_mul,mul_inv_rev,mul_assoc]

def adj : Rep G (End M) := (conjMap ρ).toHomUnits

theorem conjugate (g : G) (X : End M) :
    act (adj ρ) g X = act ρ g*X*act ρ g⁻¹ := rfl

theorem on_element (x y : G) :
    act (adj ρ) x (act ρ y) = act ρ (x*y*x⁻¹) := by rw [conjugate,map_mul,map_mul]

theorem on_element_iff (x y : G) :
    act (adj ρ) x (act ρ y) = act ρ y ↔ ⁅x,y⁆ ∈ ρ.ker := by
  rw [on_element,MonoidHom.mem_ker,commutatorElement_def,map_mul ρ _ y⁻¹,map_inv,
    mul_inv_eq_one,Units.ext_iff]
  rfl

def Stable (U : AddSubgroup M) := ∀ g : G, ∀ v ∈ U, act ρ g v ∈ U

def submap {ρ : Rep G M} (h : Stable ρ U) : G →* End U where
  toFun g := ((act ρ g).restrict U).codRestrict U (fun x => h g x.val x.property)
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    exact Subtype.ext (show act ρ 1 x.val = x.val by rw [map_one]; rfl)
  map_mul' a b := AddMonoidHom.ext fun x => Subtype.ext (act_mul ρ _ _ x.val)

def part {ρ : Rep G M} (h : Stable ρ U) : Rep G U := (submap h).toHomUnits

theorem part_act {ρ : Rep G M} (h : Stable ρ U) (x : G) (v : U) :
    (act (part h) x v).val = act ρ x v.val := rfl

theorem part_ker {ρ : Rep G M} (h : Stable ρ U) :
    x ∈ (part h).ker ↔ ∀ v ∈ U, act ρ x v = v := by
  rw [←act_iff]
  constructor
  · intro e v m
    exact congrArg (fun r : End U => (r ⟨v,m⟩).val) e
  exact fun e => AddMonoidHom.ext fun v => Subtype.ext (e v.val v.property)

end QIso.Cross
