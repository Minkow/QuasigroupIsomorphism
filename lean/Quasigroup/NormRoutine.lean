import Quasigroup.NormAnswer

/-! Complete return for one step. An invocation of the affine routine
takes an explicit set of generators. A negative answer below makes
zero calls; a positive answer makes exactly one call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
universe u v
variable {R : Type u} {B : Type v} [Ring R] [Ring B]

variable [StarRing R] [StarRing B]
open Layer

open Glue
namespace Step
variable (D : Step R B)

structure Routine (D : Step R B) where
  p : ℕ
  scalars : Module (ZMod p) R
  whole : Set R
  thin : Set R
  spans : letI := scalars
          Submodule.span (ZMod p) whole = D.full.toZModSubmodule p
  spansSkew : letI := scalars
              Submodule.span (ZMod p) thin = D.layer.skew.toZModSubmodule p
  affine : ∀ A : Set Rˣ, Subgroup.closure A = D.layer.approx →
    ∀ q, {w : Reply D.layer.approx // w.Correct (D.layer.succeeds q)}

namespace Routine
variable {D} (F : D.Routine) (h : R) (hs : star h = h)

def above (x : Rˣ) (ok : norm x - h ∈ D.layer.J)
    (A : Set Rˣ) (gen : Subgroup.closure A = D.layer.approx)
    (hs : star h = h) : Answer h := by
  letI := F.scalars
  let q := D.layer.origin x h ok hs
  obtain ⟨w,cert⟩ := F.affine A gen q
  cases w with
  | no =>
    exact ⟨.no,Congruence.reject.mpr (mt (D.layer.complete x h ok hs).mpr (Reply.rejected.mp cert))⟩
  | yes v S =>
    have rep := Reply.contains cert
    change (D.layer.centered q).error v = -q at rep
    have group := D.layer.affine_source cert
    let t := (D.layer.test x h ok hs v).mp rep
    let f := D.layer.correct_each rep S group
    have full := D.layer.strengthened rep S group F.thin F.spansSkew f.choose_spec
    exact ⟨_,accept t.choose_spec.choose_spec full⟩

def raise (hs : star h = h) (a : Answer (D.π h)) : Answer h := by
  letI := F.scalars
  obtain ⟨w,cert⟩ := a
  cases w with
  | no => exact ⟨.no,Congruence.reject.mpr (D.reject h (Congruence.reject.mp cert))⟩
  | yes y S =>
    have b := Reply.contains cert
    change norm y⁻¹ = D.π h at b
    let x := (D.up y⁻¹).choose
    have hx : norm x - h ∈ D.layer.J := (D.first x h).mpr
      (by rw [show D.project x = y⁻¹ from (D.up y⁻¹).choose_spec,b])
    let f (s : ↥S) := (D.up s.val).choose
    have gen := D.lift_generators F.whole F.spans S (source cert)
      f (fun s => (D.up s.val).choose_spec)
    exact F.above h x hx _ gen hs

end Routine
end Step
end QIso.Congruence
