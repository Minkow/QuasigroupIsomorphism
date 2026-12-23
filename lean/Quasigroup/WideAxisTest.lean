import Quasigroup.WideBoardAccess
import Quasigroup.AxisLiftProduct

/-! Attach the graph of the new matrix action to the old cover. A prescribed matrix can be recognized by two unary colors, embedded in the ordered-pair palette. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.WideAxis
open Carry Wiring Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000
open AxisLift
variable {H : Type u} [Group H] [Finite H] (v : Axis.{u})
    (p : WideBoard.Model H l n c ε) (π : G →* H) (ρ : G →* AddAut v.V)
    (inj : Function.Injective (π.prod ρ))

def graph : Cover G (AddAut v.V) where
  joint := {
    carrier := {z | ρ z.1 = z.2}
    one_mem' := map_one ρ
    mul_mem' := fun {x y} h k => (map_mul ρ x.1 y.1).trans (congrArg₂ (· * ·) h k)
    inv_mem' := fun {x} h => (map_inv ρ x.1).trans (congrArg Inv.inv h)
  }
  full g := ⟨ρ g,rfl⟩

def request (a : AddAut v.V) : Probe v.V := Probe.number (fun x => a x.1) Prod.fst

theorem specified (g : G) (t : AddAut v.V) :
    (g,t) ∈ (graph v ρ).joint ↔ (request v (ρ g)).test t := by
  rw [request,Probe.number_iff]
  change ρ g = t ↔ ∀ x y, ρ g x = t x
  exact ⟨fun h x _ => DFunLike.congr_fun h x,fun h => AddEquiv.ext (fun x => h x x)⟩

def enlarged : Cover G (space (v::l)).T := p.cover.adjoin π (graph v ρ)

def probe (g : G) : Probe (Register (v::l)) :=
  (p.probe (π g)).product (request v (ρ g))

theorem test (g : G) (t : (space (v::l)).T) :
    (g,t) ∈ (enlarged v p π ρ).joint ↔ (probe v p π ρ g).test (evaluate (v::l) t) :=
  ((p.test (π g) t.1).and (specified v ρ g t.2)).trans
    (Probe.product_iff _ _ (evaluate l t.1) (t.2 : AddAut v.V)).symm

end QIso.WideAxis

