import Quasigroup.CrossDifferences
import Quasigroup.ModuleSection

/-! The vanishing of any product of differences passes to a
subquotient, including one given by a partial equivariant relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Tensor
open Cross Gluing
universe u v w z
variable {G : Type u} [Group G] {I : Type z}
  {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

local notation "End" => AddMonoid.End

def additiveRep (G X : Type*) [Group G] [AddCommGroup X] [DistribMulAction G X] :
    Rep G X := MonoidHom.toHomUnits {
  toFun g := DistribMulAction.toAddMonoidHom X g
  map_one' := AddMonoidHom.ext (one_smul G)
  map_mul' g h := AddMonoidHom.ext (mul_smul g h) }

def wordAct (X : Type v) [AddCommGroup X] [DistribMulAction G X] (s : I → G) (L : List I) :
    End X := word (additiveRep G X) s L

theorem word_cons_apply (s : I → G) (L : List I) (i : I) (x : X) :
    wordAct X s (i::L) x = s i • wordAct X s L x - wordAct X s L x := rfl

namespace Section
variable (R : Section G X Y)

theorem word_rel (s : I → G) (L : List I) {x : X} {y : Y} (e : R.rel x y) :
    R.rel (wordAct X s L x) (wordAct Y s L y) := by
  induction L with
  | nil => exact e
  | cons i L ih => exact R.sub (R.equiv (s i) ih) ih

include R in
theorem word_zero {s : I → G} {L : List I} (h : wordAct X s L = 0) :
    wordAct Y s L = 0 := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,e⟩ := R.onto y
  have d := R.word_rel s L e
  rw [h] at d
  exact R.unique d R.zero

end Section

end QIso.Tensor
