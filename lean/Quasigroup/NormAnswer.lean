import Quasigroup.ApproximateGenerators
import Quasigroup.GroupReply

/-! Inverse representatives let us use the same left-coset convention
throughout. They are also the representatives used on multiplying
by the initial intertwiner. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
universe u v
variable {R : Type u} {B : Type v} [Ring R] [Ring B]

variable [StarRing R] [StarRing B]
open Layer

open Glue

def answers (h : R) (x : Rˣ) := norm x⁻¹ = h
abbrev Answer (h : R) := {w : Reply Rˣ // w.Correct (answers h)}

theorem inverse_coset {h : R} {x : Rˣ} (rep : norm x = h) (g : Rˣ) :
    answers h g ↔ g ∈ coset x⁻¹ (exactGroup R) := by
  rw [answers,exact_level h x rep]
  change _ ↔ (x⁻¹)⁻¹*g ∈ exactGroup R
  rw [inv_inv,← Subgroup.inv_mem_iff (H := exactGroup R) (x := x*g),mul_inv_rev]

theorem accept {h : R} {x : Rˣ} {S : Set Rˣ} (rep : norm x = h)
    (gen : Subgroup.closure S = exactGroup R) : (Reply.yes x⁻¹ S).Correct (answers h) := by
  intro g
  rw [inverse_coset rep,Reply.denotes,gen]

theorem reject {h : R} :
    (Reply.no).Correct (answers h) ↔ ¬∃ x, norm x = h := by
  rw [Reply.rejected]
  exact ⟨fun bad ⟨x,hx⟩ => bad ⟨x⁻¹,by rw [answers,inv_inv,hx]⟩,
    fun bad ⟨_,h⟩ => bad ⟨_,h⟩⟩

theorem source {h : R} {x : Rˣ} {S : Set Rˣ}
    (ok : (Reply.yes x S).Correct (answers h)) :
    Subgroup.closure S = exactGroup R := by
  have rep := Reply.contains ok
  change norm x⁻¹ = h at rep
  ext g
  have m := (ok (x*g)).symm.trans (inverse_coset rep (x*g))
  simpa only [Reply.denotes,coset,Set.mem_setOf_eq,inv_inv,inv_mul_cancel_left] using m

namespace Layer
variable (L : Layer R)

def succeeds (q : L.space) (g : L.approx) := (L.centered q).error g = -q

theorem affine_source {q : L.space} {v : L.approx} {S : Set L.approx}
    (ok : (Reply.yes v S).Correct (L.succeeds q)) :
    Subgroup.closure S = (L.centered q).homogeneous := by
  have rep := Reply.contains ok
  change (L.centered q).error v = -q at rep
  ext g
  have m := (ok (v*g)).symm.trans ((L.centered q).full_coset rep (v*g))
  simpa only [Reply.denotes,coset,Set.mem_setOf_eq,inv_mul_cancel_left] using m

end Layer
end QIso.Congruence
