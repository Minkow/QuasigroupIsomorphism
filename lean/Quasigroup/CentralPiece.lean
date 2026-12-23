import Quasigroup.GradedInterval
import Mathlib.Order.Interval.Finset.Nat

/-! The actual lower central quotient at a positive weight, written
additively, and the universal property used to act on one summand. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

abbrev Index (s n : ℕ) := ↥(Finset.Ioc s (s+n+1))

def index (p : Within s n j) : Index s n := ⟨j,Finset.mem_Ioc.mpr p⟩

theorem valid (a : Index s n) : Within s n a.val := Finset.mem_Ioc.mp a.property

abbrev den (H : Subgroup G) (j : ℕ) := (level H (j+1)).subgroupOf (level H j)
abbrev piece (H : Subgroup G) [H.Normal] (j : ℕ) := level H j ⧸ den H j

def commPiece (H : Subgroup G) [H.Normal] (hj : 0 < j) : CommGroup (piece H j) where
  __ := inferInstanceAs (Group (piece H j))
  mul_comm a b := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (den H j) a
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (den H j) b
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [←map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr
      (show ⁅x.val,y.val⁆ ∈ level H (j+1) from
        decrease H (show j+1 ≤ j+j by omega) (combine x.property y.property))

def Slot (H : Subgroup G) [H.Normal] (a : Index s n) := Additive (piece H a.val)

instance slotAdd (H : Subgroup G) [H.Normal] (a : Index s n) : AddCommGroup (Slot H a) := by
  letI := commPiece H (valid a).pos
  exact inferInstanceAs (AddCommGroup (Additive (piece H a.val)))

def put (H : Subgroup G) [H.Normal] (a : Index s n) (x : level H a.val) : Slot H a :=
  Additive.ofMul (QuotientGroup.mk' (den H a.val) x)

theorem onto (H : Subgroup G) [H.Normal] (a : Index s n) : Function.Surjective (put H a) := by
  intro b
  obtain ⟨x,h⟩ := QuotientGroup.mk'_surjective (den H a.val) (Additive.toMul b)
  exact ⟨x,congrArg Additive.ofMul h⟩

instance slotFinite (H : Subgroup G) [H.Normal] [Finite G] (a : Index s n) :
    Finite (Slot H a) :=
  Finite.of_surjective _ (onto H a)

theorem put_mul {a : Index s n} (x y : level H a.val) :
    put H a (x*y) = put H a x + put H a y :=
  congrArg Additive.ofMul (map_mul (QuotientGroup.mk' _) x y)

theorem zero_iff {a : Index s n} (x : level H a.val) :
    put H a x = 0 ↔ x.val ∈ level H (a.val+1) := by
  change QuotientGroup.mk' (den H a.val) x = 1 ↔ _
  exact QuotientGroup.eq_one_iff _

def Read.induced {a : Index s n} (r : Read H a.val f) : Slot H a →+ M :=
  let p : level H a.val →* Multiplicative M := {
    toFun x := Multiplicative.ofAdd (f x.val)
    map_one' := congrArg Multiplicative.ofAdd r.one
    map_mul' x y := congrArg Multiplicative.ofAdd (r.mul x.property y.property)
  }
  MonoidHom.toAdditiveLeft (QuotientGroup.lift (den H a.val) p
    (fun _ m => congrArg Multiplicative.ofAdd (r.kill m)))

theorem Read.evaluation {a : Index s n} (r : Read H a.val f) (x : level H a.val) :
    r.induced (a := a) (put H a x) = f x.val := rfl

end QIso.Weighted
