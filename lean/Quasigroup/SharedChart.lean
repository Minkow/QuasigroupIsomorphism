import Quasigroup.SharedRectangle
import Quasigroup.SharedMenu

/-! Encode the graph by the idempotent that reads then reinserts its dependent coordinate. The deleted slot is fixed, so equality of these idempotents identifies the transported chart. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Plot Palette Numbering.Paper
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
variable {e e' : Move s t}
open Cluster

def projector (g : Chart s) : Cell s →+ Cell s := g.write.comp g.read

theorem projector_move (e : Move s t) (g : Chart s) :
    projector (e.send g) = act e.act e.act (projector g) := by
  ext x
  obtain ⟨y,rfl⟩ := e.act.surjective x
  rw [Cluster.square]
  change (e.send g).write ((e.send g).read (e.act y)) = _
  rw [Move.read,Move.write]
  rfl

theorem identify (e e' : Move s t) (g : Chart s)
    (h : projector (e.send g) = projector (e'.send g)) : e.send g = e'.send g := by
  induction e with
  | nil => cases g
  | @cons B C s t c e ih =>
    cases e' with
    | cons c' e' =>
      cases g with
      | last L =>
        apply congrArg (Chart.last (B := C))
        ext x
        exact congrArg (fun y => (along t C y).2) (DFunLike.congr_fun h (join x 0))
      | old g =>
        apply congrArg (Chart.old (B := C))
        apply ih
        ext x
        exact congrArg (init C t) (DFunLike.congr_fun h (join x 0))

theorem graph (h : Same G F e₀ k e e') (g : Chart s)
    (v : Narrow (rel G F) k (fun d => d.send g)) :
    e.send g = e'.send g := by
  apply identify
  rw [projector_move,projector_move]
  apply ordinary h
  have y := v.map projector
  simp_rw [projector_move] at y
  exact y

end QIso.Shared

