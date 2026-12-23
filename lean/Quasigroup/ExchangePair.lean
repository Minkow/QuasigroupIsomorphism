import Quasigroup.SingleUnit

/-! Embed the unit group of one exchanged block in the isometry group. -/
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

theorem dual_off {i j : I} (a : (E i)ˣ) (h : j ≠ D.mate i) :
    (dual E (put E i a)).val j = 1 := by
  apply inverse_one E (star (put E i a))
  apply D.one
  exact put_off E a (fun t => h ((D.twice j).symm.trans (congrArg D.mate t)))

theorem pair_commute {i : I} (ne : D.mate i ≠ i) (a b : (E i)ˣ) :
    Commute (put E i a) (dual E (put E i b)) := by
  apply Units.ext
  funext j
  rw [Units.val_mul,Units.val_mul,Pi.mul_apply,Pi.mul_apply]
  by_cases t : j = i
  · subst j
    rw [D.dual_off b ne.symm,mul_one,one_mul]
  rw [put_off E a t,mul_one,one_mul]

def pairHom (i : I) (ne : D.mate i ≠ i) : (E i)ˣ →* ProductUnits E where
  toFun a := put E i a * dual E (put E i a)
  map_one' := by rw [map_one,map_one,mul_one]
  map_mul' a b := by
    rw [map_mul,map_mul,mul_assoc,mul_assoc,← mul_assoc (put E i b),
      (D.pair_commute ne b a).eq,mul_assoc]

theorem pair_mem {i : I} (ne : D.mate i ≠ i) (a : (E i)ˣ) :
    D.pairHom i ne a ∈ Layer.exactGroup (∀ i, E i) := by
  rw [unitary]
  change dual E (put E i a * dual E (put E i a)) = _
  rw [map_mul,dual_dual,← (D.pair_commute ne a a).eq]
  rfl

theorem pair_self {i : I} (ne : D.mate i ≠ i) (a : (E i)ˣ) :
    (D.pairHom i ne a).val i = a.val := by
  change (put E i a).val i * (dual E (put E i a)).val i = _
  rw [D.dual_off a ne.symm,mul_one,put_self]

theorem pair_off {i j : I} (ne : D.mate i ≠ i) (a : (E i)ˣ) (h : j ≠ i)
    (k : j ≠ D.mate i) : (D.pairHom i ne a).val j = 1 := by
  change (put E i a).val j * (dual E (put E i a)).val j = _
  rw [D.dual_off a k,mul_one,put_off E a h]

end Matching
end QIso.StarBlocks
