import Quasigroup.FibreResidualSection

/-! An operator on the row space and the induced map on the residual module can be compared on representatives. The comparison is stable under composition and subtraction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

variable {d : ℕ} {A B : End (ZMod p) (Space L.D)} {f g : End (ZMod p) (Rest L d)}

structure Tracks (A : End (ZMod p) (Space L.D)) (f : End (ZMod p) (Rest L d)) : Prop where
  big : ∀ x ∈ Clear L d, A x ∈ Clear L d
  val : ∀ x (h : x ∈ Clear L d),
    (f (cls (Clear L d) (Image L) x h)).val = (Image L).mkQ (A x)

namespace Tracks

theorem one : Tracks (L := L) (d := d) 1 1 := ⟨fun _ h => h,fun _ _ => rfl⟩

theorem sub (q : Tracks A f) (r : Tracks B g) : Tracks (A-B) (f-g) := by
  refine ⟨fun x h => (Clear L d).sub_mem (q.big x h) (r.big x h),?_⟩
  intro x h
  let y := cls (Clear L d) (Image L) x h
  change (f y).val - (g y).val = (Image L).mkQ (A x - B x)
  rw [map_sub]
  exact congrArg₂ (· - ·) (q.val x h) (r.val x h)

theorem mul (q : Tracks A f) (r : Tracks B g) : Tracks (A*B) (f*g) := by
  refine ⟨fun x h => q.big _ (r.big x h),?_⟩
  intro x h
  have e : g (cls (Clear L d) (Image L) x h) =
      cls (Clear L d) (Image L) (B x) (r.big x h) := Subtype.ext (r.val x h)
  change (f (g _)).val = (Image L).mkQ (A (B x))
  rw [e,q.val]

theorem zero (q : Tracks A f) :
    f = 0 ↔ ∀ x ∈ Clear L d, A x ∈ Image L := by
  constructor
  · intro e x h
    have t := q.val x h
    rw [e,LinearMap.zero_apply] at t
    exact (Submodule.Quotient.mk_eq_zero (Image L)).mp t.symm
  intro h
  apply LinearMap.ext
  intro y
  obtain ⟨x,hx,rfl⟩ := representative _ _ y
  exact Subtype.ext ((q.val x hx).trans ((Submodule.Quotient.mk_eq_zero _).mpr (h x hx)))

end Tracks

theorem tracks [DecidableEq I] [DecidableEq J] (b : U.answer S d) :
    Tracks (rows U S d b) (U.representation S d b) :=
  ⟨fun _ h => (U.motion S (U.choose S d b)).annihilator h,fun _ _ => rfl⟩

end QIso.FibreResidual

