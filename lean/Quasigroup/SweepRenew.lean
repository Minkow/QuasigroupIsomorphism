import Quasigroup.SweepBranches

/-! When the chosen root is already known, only the unary conditions need to be tested. A different target carrier in this case is an immediate rejection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
namespace Problem
variable (o : Sheet H K) (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S)
  (K' : Stage Q) (a : Ink α)

omit [Fintype α] in
theorem equal {D : Stage P} (e : H.S = D.S) : H = D := by
  cases H
  cases D
  congr

def repaint := ((Run.fromSheet o).tint Run.member Run.member_ok a).map.write (S := H.S) (T := K.S)

theorem repaint_exact :
    (extending o (H' := H) (Subset.refl _) K a).Exact (repaint o a) := by
  intro f
  dsimp only
  rw [shape]
  unfold repaint
  refine Iff.trans ?_ (Motion.write_iff _ _).symm
  apply and_congr_left
  intro _
  change (_ ∧ Rows H K a f) ↔ ((Run.fromSheet o).tint Run.member Run.member_ok a).Reads f
  rw [Run.reads_tint,Run.fromSheet_iff]
  exact ⟨fun h => ⟨h.1,h.2.labels⟩, fun h =>
    ⟨h.1,(o.check f h.1).range,(o.check f h.1).product,h.2⟩⟩

variable (e : H.S = H'.S)

def renew := if K.S = K'.S then repaint o a else none

include e in
theorem renew_exact :
    (extending o (H' := H') (le_of_eq e) K' a).Exact (renew o K' a) := by
  obtain rfl := equal e
  unfold renew
  split
  next h =>
    obtain rfl := equal h
    exact repaint_exact o a
  next h =>
    apply Reply.rejected.mpr
    rintro ⟨f,t⟩
    have z := ((extending o (H' := H) (Subset.refl _) K' a).shape f).mp t
    exact h (coe_injective ((o.check f z.1.1).range.symm.trans z.1.2.range))

end Problem

end QIso.Sweep

