import Quasigroup.ExchangePair

/-! Coordinate tests for adjoint norms on the fixed blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks
open Congruence
universe u v w t
variable {I : Type u} [DecidableEq I] (E : I → Type v) [∀ i, Ring (E i)]
    [StarRing (∀ i, E i)]

namespace Matching
variable {E} (D : Matching E)

theorem projection_norm {i : I} (t : D.mate i = i) (x : ProductUnits E) :
    letI := D.fixed i t
    norm (get E i x) = norm x i := by
  change reverse i (x.val i) * x.val i = star x.val i * x.val i
  rw [D.projects t]

theorem projection_iso {i : I} (t : D.mate i = i) {x : ProductUnits E}
    (hx : x ∈ Layer.exactGroup (∀ i, E i)) :
    letI := D.fixed i t
    get E i x ∈ Layer.exactGroup (E i) := by
  letI := D.fixed i t
  exact (D.projection_norm t x).trans (congrFun (show norm x = 1 from hx) i)

theorem fixed_mem {i : I} (t : D.mate i = i) (a : (E i)ˣ)
    (ha : letI := D.fixed i t; a ∈ Layer.exactGroup (E i)) :
    put E i a ∈ Layer.exactGroup (∀ i, E i) := by
  change norm (put E i a) = 1
  funext j
  by_cases e : j = i
  · subst j
    letI := D.fixed i t
    have p : get E i (put E i a) = a := Units.ext (put_self E i a)
    rw [← D.projection_norm t,p]
    exact ha
  have ne : D.mate j ≠ i := fun k => e ((D.twice j).symm.trans ((congrArg D.mate k).trans t))
  change star (put E i a).val j * (put E i a).val j = 1
  rw [D.one j (put_off E a ne),one_mul,put_off E a e]

theorem mate_one {x : ProductUnits E} (hx : x ∈ Layer.exactGroup (∀ i, E i))
    {i : I} (h : x.val i = 1) : x.val (D.mate i) = 1 := by
  rw [← (unitary E x).mp hx]
  apply inverse_one E (star x)
  apply D.one
  rw [D.twice]
  exact h

end Matching
end QIso.StarBlocks
