import Quasigroup.AxisLiftProduct

/-! Pulling a cover back along any homomorphism composes the source of the test. Adding a retained axis appends one pair coloring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable {ε : ℝ}
open Shifts
variable (a : Axis.{u})
set_option maxHeartbeats 2500000

variable {E : Cover G (space l).T} {U : Type u} [Group U] (π : U →* G)
    {F : Cover U (AddAut a.V)}

theorem Encoded.pull (h : Encoded E) : Encoded (E.pull π) := by
  obtain ⟨q,r⟩ := h
  exact ⟨fun g => q (π g),fun g t => r (π g) t⟩

theorem Encoded.adjoin (h : Encoded E) (k : Single a F) :
    Encoded (l := a::l) (E.adjoin π F) := by
  obtain ⟨q,r⟩ := h
  obtain ⟨p,s⟩ := k
  refine ⟨fun g => (q (π g)).product (p g),fun g t => ?_⟩
  exact ((r (π g) t.1).and (s g t.2)).trans
    (Probe.product_iff _ _ (evaluate l t.1) (t.2 : AddAut a.V)).symm

theorem Encoded.trivial (D : Cover G (space ([] : List Axis.{u})).T) :
    Encoded (l := []) D := by
  refine ⟨fun _ => Probe.fixed _,fun g t => ?_⟩
  obtain ⟨y,m⟩ := D.full g
  have e : y = t := Subsingleton.elim (α := PUnit.{u+1}) _ _
  exact iff_of_true (e ▸ m) ((Probe.fixed_iff _).mpr (fun _ => rfl))

theorem Encoded.bot [Subsingleton G] (b : E.joint = ⊥) : Encoded E := by
  refine ⟨fun _ => Probe.fixed _,fun g t => ?_⟩
  rw [b,Subgroup.mem_bot,Probe.fixed_iff]
  constructor
  · intro h
    have u : t = 1 := congrArg Prod.snd h
    rw [u]
    exact identity l
  exact fun r => Prod.ext (Subsingleton.elim _ _) (faithful l t r)

end QIso.AxisLift

