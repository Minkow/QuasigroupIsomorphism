import Quasigroup.TwinSlot
import Quasigroup.ContraDual

/-! An additive intertwining equivalence carries the fixed subspace and the quotient identities to the new slot. The dual action uses the inverse. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving Signed Parabolic Parabolic.Side Detection Tensor
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {p : ℕ} [Fact p.Prime] {m n L k : ℕ}
  {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  {Y : Type j} [AddCommGroup Y] [Module (ZMod p) Y]

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000

open BlockTest
variable {C : Axis.{v,i} p A m} {ρ : A →* AddAut X} {σ : A →* AddAut Y}

def dualAction (p : ℕ) (ρ : A →* AddAut X) : A →* AddAut (Covector p X) :=
  letI : DistribMulAction A X := DistribMulAction.compHom _ ρ
  letI : DistribMulAction A (Covector p X) := contra p X
  DistribMulAction.toAddAut _ _

theorem dual_value (p : ℕ) (ρ : A →* AddAut X) (g : A) (z : Covector p X) (x : X) :
    dualAction p ρ g z x = z (ρ g⁻¹ x) := rfl

variable (s : Slot C ρ) (e : X ≃+ Y)

def Slot.image : Submodule (ZMod p) Y := s.E.map (e.toAddMonoidHom.toZModLinearMap p)

theorem Slot.project (x y : X) (h : s.E.mkQ x = s.E.mkQ y) :
    (s.image e).mkQ (e x) = (s.image e).mkQ (e y) := by
  apply (Submodule.Quotient.eq _).mpr
  rw [←map_sub]
  exact Submodule.mem_map.mpr ⟨_,(Submodule.Quotient.eq _).mp h,rfl⟩

def Slot.transport (law : ∀ a x, e (ρ a x) = σ a (e x)) : Slot C σ where
  E := s.image e
  fixed a y h := by
    obtain ⟨x,m,rfl⟩ := Submodule.mem_map.mp h
    change σ a (e x) = e x
    rw [←law,s.fixed a x m]
  fn := e.toAddMonoidHom.comp s.fn
  cover y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨z,t⟩ := s.cover x
    exact ⟨z,s.project e _ _ t⟩
  law g z := (s.project e _ _ (s.law g z)).trans (congrArg _ (law g (s.fn z)))

end QIso.Twins
