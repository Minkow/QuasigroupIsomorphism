import Quasigroup.SweepMaterial
import Quasigroup.SiftCost

/-! A complete rooted extension test. A mismatch of the generated target is a sound local rejection. The membership routine uses the whole point set as a faithful base. -/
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
namespace Run
variable (D : Run (Perm α) A B) (u : P.gen A = ↑H.S) (a : Ink α)

def member (g : Perm α) (L : List (Perm α)) :=
  let U : List α := univ.toList
  Sims.member U U.length g L

theorem member_ok (g : Perm α) (L : List (Perm α)) :
    member g L = true ↔ g ∈ groupOf L :=
  Sims.faithful (U := univ.toList) (fun x => by simp) g L

def complete (K : Stage Q) :=
  if v : Q.gen B = ↑K.S then
    let d := (D.expanded P Q member member_ok).changeSets u v
    (d.tint member member_ok a).map.write (S := H.S) (T := K.S)
  else none

theorem complete_iff (K : Stage Q) (f : Perm α) :
    Has (D.complete u a K) f ↔
      (D.Reads f ∧ Rows H K a f) ∧ ∀ x ∉ H.S, f x = anchor H.S K.S x := by
  have image (j : D.Reads f) (h : Rows H K a f) : Q.gen B = ↑K.S := by
    have t := ((D.expanded P Q member member_ok).onto ((D.expanded_iff P Q member member_ok f).mpr
      ⟨j,by rw [u]; exact h.product⟩))
    exact t.symm.trans (by rw [u]; exact h.range)
  unfold complete
  split
  next v =>
    let d := (D.expanded P Q member member_ok).changeSets u v
    rw [Motion.write_iff]
    refine and_congr_left fun _ => ?_
    change (d.tint member member_ok a).Reads f ↔ _
    rw [reads_tint]
    have range := d.onto (f := f)
    unfold d at range ⊢
    rw [reads_change,expanded_iff,u] at range ⊢
    exact ⟨fun ⟨j,h⟩ => ⟨j.1,range j,j.2,h⟩,
      fun ⟨j,h⟩ => ⟨⟨j,h.product⟩,h.labels⟩⟩
  next v => exact ⟨False.elim,fun ⟨⟨j,h⟩,_⟩ => (v (image j h)).elim⟩

end Run

end QIso.Sweep

