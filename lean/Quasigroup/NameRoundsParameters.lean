import Quasigroup.NameRoundsObserve

/-! Use the source additive group as the sole parameter space. The seed is an additive identification and has no color or name requirements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000
variable [Add V] [Add W] (A : Profile P V) (B : Profile Q W) (t : V ≃+ W)

def cross (t : V ≃+ W) (x : AddAut V) := x.trans t

def compatible (x : AddAut V) : Prop := ∃ d, Match A B d (cross t x)

def pair (j : ℕ) (x : AddAut V) (i : Index A j) (k : Index B j) : Prop :=
  ∃ d, Match A B d (cross t x) ∧ ∃ a b,
    d (A.name a) = B.name b ∧ label A j a = i ∧ label B j b = k

abbrev Prefix (j n : ℕ) := Track (compatible A B t) (pair A B t j) n

def vectors (r : Range (AddAut V)) : r.Way V W where
  map x _ := (cross t x).toEquiv
  triple := by
    intro g h k l _ _ _ _ e a
    subst l
    change t (g (h.symm (k a))) = t (g (h.symm (t.symm (t (k a)))))
    rw [AddEquiv.symm_apply_apply]

def start (r : Range (AddAut V)) : r.Way (Start V) (Start W) :=
  (Range.Way.fixed PUnit).sum (vectors t r)

def expand {r : Range (AddAut V)} (f : r.Way (Index A j) (Index B j)) :
    r.Way (More (Index A j)) (More (Index B j)) where
  map x h := change (f.map x h)
  triple := (f.sum ((f.prod f).tag Slot)).triple

end QIso.NameRounds

