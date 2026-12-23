import Quasigroup.FollowReader
import Quasigroup.FollowLifted

/-! All input data for gluing come from the chosen chart, its target decoding and the current partial record. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
namespace View
variable {g : Perm α}
variable (V : View (pos H (p::L)) Q)
open Geometry.ZScale Outline
variable (W : Chart p n z) (c : ReadyFor (H.scope p.mark) V.localStage z)
theorem picked_range :
    Subtype.val '' (↑W.U.extension : Set ↥(H.spanned p.mark)) = (↑(H.spanned W.picked) : Set α) := by
  have e := (H.includeScope p.mark).spread (Stage.layoutNames W.U)
  rw [Stage.layoutSpan] at e
  exact e

theorem picked_has (x : ↥(H.spanned p.mark)) (i : x ∈ W.U.extension) :
    x.val ∈ H.spanned W.picked :=
  show x.val ∈ (↑(H.spanned W.picked) : Set α) from
    (picked_range W) ▸ Set.mem_image_of_mem Subtype.val
      (show x ∈ (↑W.U.extension : Set ↥(H.spanned p.mark)) from i)


def command (Z : V.Layouts c) : Request (H.spanned W.picked) :=
  .impose _ (W.U.guard_on Subtype.val Subtype.val Z (picked_has W))

def incoming := lifted H p.mark W.U (Stage.valid W.r) rfl rfl W.picked
  (by rw [Chart.picked,Stage.whole_ticket]; rfl)

def outgoing (Z : V.Layouts c) :=
  lifted V.stage V.top Z c.valid rfl rfl (V.up Z.names) rfl

theorem recognized (Z : V.Layouts c) :
    (incoming W).Enforces (V.outgoing c Z) (V.command W c Z) := by
  intro f
  constructor
  · rintro ⟨e,g,u,z⟩
    exact ⟨e,g,(Layout.becomes (L := W.U) (Z := Z) (Stage.valid W.r) c.valid e g).mp u,
      fun x => (z x).symm⟩
  rintro ⟨e,g,u,z⟩
  exact ⟨e,g,(Layout.becomes (L := W.U) (Z := Z) (Stage.valid W.r) c.valid e g).mpr u,
    fun x => (z x).symm⟩

end View

end QIso.Follow

