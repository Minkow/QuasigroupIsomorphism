import Quasigroup.FollowPlacement

/-! At a joint edge use the small-batch alternative to actually call the comparison procedure, retaining only its projected record. -/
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
variable (Z : V.Layouts c) (tight : Stage.BoundedBlocks W.U)

theorem cap : Fintype.card ↥W.U.extension ≤ 2^((Fintype.card α).log2+1) :=
  (Fintype.card_le_of_injective (incoming W).i (incoming W).i.injective).trans
    Nat.lt_log2_self.le

include tight in
theorem thin :
    ∀ x, Glue.Small W.U.table ↑(W.U.base (Stage.valid W.r)).S
      (W.U.family (Stage.valid W.r)).E (2^(z^6)*(W.U.base (Stage.valid W.r)).S.card) x := by
  rw [Layout.base_size,mul_comm]
  exact tight

def compare : Sheet (expand H W.picked) (expand V.stage (V.up Z.names)) :=
  (incoming W).evaluate (V.outgoing c Z) V.sheet (H.contains _)
    (mark H V.stage W.picked (V.up Z.names)) (V.command W c Z)
    (thin W tight) (cap W) (V.recognized W c Z)

theorem compare_exact (g : Perm α) :
    (V.compare W c Z tight).permits g ↔
      (V.grow W.picked (V.up Z.names) (V.command W c Z)).sheet.permits g :=
  (incoming W).correct (V.outgoing c Z) V.sheet (H.contains _)
    (mark H V.stage W.picked (V.up Z.names)) (V.command W c Z)
    (thin W tight) (cap W) (V.recognized W c Z) g

def interior : ℕ :=
  (incoming W).cost (V.outgoing c Z) V.sheet (mark H V.stage W.picked (V.up Z.names))
    (V.command W c Z) (thin W tight) (cap W)

theorem interior_bound : V.interior W c Z tight ≤
    3 + 6*(((Fintype.card α).log2+1)*z^6*Fintype.card α) :=
  ((incoming W).charge (V.outgoing c Z) V.sheet (mark H V.stage W.picked (V.up Z.names))
    (V.command W c Z) (thin W tight) (cap W)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Fintype.card_le_of_injective (incoming W).i (incoming W).i.injective))) _)

end View

end QIso.Follow

