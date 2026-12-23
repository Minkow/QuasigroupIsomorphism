import Quasigroup.FibreLiftImage

/-! Assemble one full source group by adjoining the independent kernel to the lift differences. The negative case requires no lifts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLift
open Short Glue Schreier
universe u v w t r
variable {H : Type u} [Group H] {G : Type v} [Group G] {π : H →* G} {P : Set H}
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 15200
variable (d : Data π P) {b : G} {T : List G} (e : π '' P = coset b (groupOf T))

theorem extra_eq {W : Subgroup H} (eq : P = coset (rep d e) W) :
    groupOf (d.extra (rep d e) (d.correct _ (found e)).1) = W ⊓ π.ker := by
  ext x
  rw [d.kernel,Subgroup.mem_inf,MonoidHom.mem_ker]
  refine and_congr ?_ Iff.rfl
  apply Iff.trans (Set.ext_iff.mp eq _)
  change (rep d e)⁻¹*(rep d e*x) ∈ W ↔ _
  rw [inv_mul_cancel_left]

theorem recover : P = coset (rep d e) (groupOf (all d e)) := by
  obtain ⟨W,h⟩ := d.closed.coset_of_mem (show rep d e ∈ P from (d.correct _ _).1)
  have eq : {x | x ∈ all d e} =
      {x | x ∈ keys d e} ∪ {x | x ∈ d.extra (rep d e) (d.correct _ (found e)).1} :=
    Set.ext fun _ => List.mem_append
  have gen : groupOf (all d e) = W := by
    rw [groupOf,eq]
    exact Gluing.generate_lifts π W _ _ (acting d e h) (onto d e h) (extra_eq d e h)
  exact h.trans (congrArg (coset (rep d e)) gen.symm)

def restore (q : State G) (h : (reply q).Correct (fun x => x ∈ π '' P)) : State H :=
  match q, h with
  | none, _ => none
  | some (y,L), k =>
    let eq : π '' P = coset y (groupOf L) := Set.ext k
    some (rep d eq,all d eq)

end QIso.FibreLift

