import Quasigroup.AdjointRing
import Quasigroup.RankProduct

/-! The transporter of an ordered family of bilinear forms in the
isometry group of the fixed form, with exactly the same representatives
and generators as in the intertwining problem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Module LinearMap
universe u v w
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ι : Type w}

namespace Pairing
abbrev Forms (k V ι : Type*) [Field k] [AddCommGroup V] [Module k V] :=
  ι → LinearMap.BilinForm k V

variable (J : Pairing k V) (A B : Forms k V ι)

def encode : ι → End k V := fun i => (A i).symmCompOfNondegenerate J.form J.reg

theorem evaluation (i : ι) (x y : V) :
    J.form (J.encode A i x) y = A i x y :=
  (A i).symmCompOfNondegenerate_left_apply J.reg y x

def compares (g : (End k V)ˣ) :=
  J.keeps g ∧ ∀ i x y, A i x y = B i (g.val x) (g.val y)

theorem intertwiner (g : (End k V)ˣ) :
    J.compares A B g ↔ Intertwines (J.encode A) (J.encode B) g ∧ J.keeps g := by
  constructor
  · rintro ⟨iso,all⟩
    refine ⟨fun i => LinearMap.ext fun x => ?_,iso⟩
    apply sub_eq_zero.mp
    apply J.reg
    intro y
    obtain ⟨z,rfl⟩ := (Ranks.equiv g).surjective y
    change J.form (g.val (J.encode A i x) - J.encode B i (g.val x)) (g.val z) = 0
    rw [J.form.sub_left,iso,J.evaluation,J.evaluation,all,sub_self]
  rintro ⟨t,iso⟩
  refine ⟨iso,fun i x y => ?_⟩
  have e : g.val (J.encode A i x) = J.encode B i (g.val x) :=
    congrArg (fun a : End k V => a x) (t i)
  rw [← J.evaluation A,← J.evaluation B,← e,iso]

theorem as_isometry (g : (End k V)ˣ) :
    letI := J.adjoint
    J.compares A B g ↔ isometry (J.encode A) (J.encode B) g := by
  letI := J.adjoint
  rw [J.intertwiner,J.norm_test,isometry]

open Glue Filtration

abbrev Result := {w : Reply (End k V)ˣ // w.Correct (J.compares A B)}

def solve
    (h : letI := J.adjoint
         ∃ a, Both (J.encode A) (J.encode B) a)
    (procedure : letI := J.adjoint
                 ∀ (a : (End k V)ˣ) (t : Both (J.encode A) (J.encode B) a),
                   Answer (target t)) : J.Result A B := by
  letI := J.adjoint
  let out := restore h.choose_spec (procedure _ h.choose_spec)
  exact ⟨out.val,fun g => (J.as_isometry A B g).trans (out.property g)⟩

theorem fail
    (h : letI := J.adjoint
         ¬ ∃ a, Both (J.encode A) (J.encode B) a) :
    Reply.no.Correct (J.compares A B) := by
  letI := J.adjoint
  exact fun g => (J.as_isometry A B g).trans (no_joint h g)

end Pairing
end QIso.Congruence
