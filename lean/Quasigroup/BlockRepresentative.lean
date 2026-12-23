import Quasigroup.BlockGenerators

/-! Orient every two-element orbit once. The norm representative on
the smaller coordinate is the target, and on the larger it is one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks
open Congruence
universe u v w t
variable {I : Type u} [LinearOrder I] (E : I → Type v) [∀ i, Ring (E i)]
    [StarRing (∀ i, E i)]

namespace Matching
variable {E} (D : Matching E)

variable {h : ∀ i, E i} (hu : IsUnit h) (r : D.Solved h)

def choice (i : I) : (E i)ˣ :=
  if t : D.mate i = i then
    letI := D.fixed i t
    (r i t).x
  else if i < D.mate i then get E i hu.unit else 1

def join : ProductUnits E := pack E (D.choice hu r)

theorem small {i : I} (lt : i < D.mate i) : (D.join hu r).val i = h i := by
  change (D.choice hu r i).val = _
  rw [choice,dif_neg lt.ne',if_pos lt]
  rfl

theorem large {i : I} (lt : D.mate i < i) : (D.join hu r).val i = 1 := by
  change (D.choice hu r i).val = _
  rw [choice,dif_neg lt.ne,if_neg lt.not_gt,Units.val_one]

theorem works (hs : star h = h) : norm (D.join hu r) = h := by
  funext i
  rcases lt_trichotomy i (D.mate i) with lt|eq|gt
  · have gt : D.mate (D.mate i) < D.mate i := by rwa [D.twice]
    rw [norm,Pi.mul_apply,D.small hu r lt,D.one i (D.large hu r gt),one_mul]
  · letI := D.fixed i eq.symm
    rw [← D.projection_norm eq.symm,join,get_pack,choice,dif_pos eq.symm]
    exact (r i eq.symm).eq
  have lt : D.mate i < D.mate (D.mate i) := by rwa [D.twice]
  rw [norm,Pi.mul_apply,D.large hu r gt,mul_one,D.local_star (D.small hu r lt),hs]

variable [Fintype I]

def solve (h : ∀ i, E i) (hs : star h = h) (hu : IsUnit h)
    (a : D.Ready h) (L : ∀ i, Set (E i)ˣ) (full : ∀ i, Subgroup.closure (L i) = ⊤) :
    Answer h := by
  by_cases ok : D.good a
  · let chosen := D.extract a ok
    exact ⟨_,accept (D.works hu chosen hs) (D.complete chosen L full)⟩
  exact ⟨.no,reject.mpr (fun ex => ok (D.needed a ex))⟩

end Matching
end QIso.StarBlocks
