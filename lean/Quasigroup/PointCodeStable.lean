import Quasigroup.PointCodeDisplay
import Quasigroup.KnownSweepRound
import Quasigroup.KnownSweepShade

/-! Keep the old source coordinates literal under root insertions, point tests and multiplication rounds. A reset may change the padding but preserves this information. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Factors Clifford PrimeCuts KnownBoard Short Schreier Glue
variable {n c : ℕ} {ε : ℝ} {d : Data α l}
  {H K : Subgroup (Perm α)} [Fintype α] {s s' : State (Perm α)}

open Grow Sweep
variable {A B A' B' I J : Set α} {U W : Finset α} {r : Perm α} {L : List (Perm α)}
    {P Q : Table α}

open KnownSweep
namespace Ready
variable {D : Run (Perm α) A B} (h : Ready D d n c ε)

include h

theorem previous : Enabled D l n c ε := ⟨h.faithful,h.accounts.forget⟩

theorem attach {x y : α} (hx : x ∉ A) (hy : y ∉ B) (win : Window n c ε) :
    Ready (D.attach hx hy) d n c ε := by
  obtain ⟨I,J,s,q⟩ := h.original
  refine ⟨(h.previous.attach hx hy win).faithful,h.accounts,I,J,s,
    q.inside.trans (Set.subset_insert x _),q.range,?_⟩
  intro g t z m
  let u : ↥A := ⟨z.val,q.inside m⟩
  change (Sweep.add hx hy (D.map.act g t) (oldPoint x u)).val = _
  rw [add_old]
  exact q.same g t u m

variable (out : State (Perm α)) (win : Window n c ε)

include win

theorem tint (a : Ink α) (ok : (reply out).Correct (goal (.colors D a))) :
    Ready (shade D a out ok) d n c ε := by
  obtain ⟨I,J,s,q⟩ := h.original
  have keep (g) (e : Has out g) : Has D.out g := ((ok g).mpr e).choose
  exact ⟨(shade_enabled D a out ok h.previous win).faithful,h.accounts.sub keep,
    I,J,s,q.inside,(fun g u => q.range g (keep g u)),fun g u => q.same g (keep g u)⟩

theorem grow (ok : (reply out).Correct (goal (.equality D P Q))) :
    Ready (round D P Q out ok) d n c ε := by
  obtain ⟨I,J,s,q⟩ := h.original
  have keep (g) (e : Has out g) : Has D.out g := ((ok g).mpr e).choose
  refine ⟨(round_enabled D P Q out ok h.previous win).faithful,h.accounts.sub keep,
    I,J,s,q.inside.trans (Grow.old _ _),(fun g u => q.range g (keep g u)),?_⟩
  intro g u x m
  let v : ↥A := ⟨x.val,q.inside m⟩
  have down : Compatible (Grow.read P id) (Grow.read Q id)
      (D.map.letters.act g (keep g u)) :=
    fun r t => ((ok g).mpr u).choose_spec (r,t)
  have e := congrArg Subtype.val (down.eval (.inl v))
  exact e.trans (q.same _ _ v m)

end Ready

end QIso.PointCode

