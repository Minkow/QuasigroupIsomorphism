import Quasigroup.FollowOffers
import Quasigroup.TicketPoints

/-! The same block witness supplies the required unary color and the small menu of old orbit images. -/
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
open Geometry.ZScale
variable (W : Chart p n z) (c : ReadyFor (H.scope p.mark) V.localStage z)
variable (Z : V.Layouts c) (x y : ↥W.U.extension)

def pointGuard (b : ↥Z.extension) :=
  Ink.color (W.U.pixels Subtype.val (Stage.valid W.r) x)
    (Z.pixels Subtype.val c.valid b)

def block (b : ↥Z.extension) := V.up (Z.portion c.valid b)

theorem in_block {j : H.Arrow V.stage} {d : (H.scope p.mark).Arrow V.localStage}
    (t : V.Tracks j d) (m : W.U.Readout Z d.e) :
    ∃ b : ↥Z.extension, (W.oneBlock x).image j.action = V.block c Z b ∧
      j.e ∈ (V.pointGuard W c Z x b).accepts := by
  obtain ⟨b,v,a⟩ := m.pixels Subtype.val Subtype.val (j := d.action) (f := j.e) t.2.2
    (fun _ => rfl) (Stage.valid W.r) c.valid x
  exact ⟨b,by rw [Chart.oneBlock,Stage.one_ticket,t.up_eq,v]; rfl,a⟩

def fromPoints (q : ↥Z.extension × ↥Z.extension) :=
  V.menu (W.oneBlock x) (W.oneBlock y) (V.block c Z q.1) (V.block c Z q.2)
    (z^6) ((V.pointGuard W c Z x q.1).meet (V.pointGuard W c Z y q.2))

theorem points_live (h : Stage.LargePair W.U x y)
    {j : H.Arrow V.stage} {d : (H.scope p.mark).Arrow V.localStage}
    (old : j.e ∈ V.live) (t : V.Tracks j d) (m : W.U.Readout Z d.e) :
    ∃ q, ∃ U ∈ V.fromPoints W c Z x y q, j.e ∈ U.live := by
  obtain ⟨a,v,i⟩ := V.in_block W c Z x t m
  obtain ⟨b,w,r⟩ := V.in_block W c Z y t m
  exact ⟨(a,b),V.menu_live _ _ _ _ (W.pair h) j old ⟨i,r⟩ v w⟩

end View

end QIso.Follow

