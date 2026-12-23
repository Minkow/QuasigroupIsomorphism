import Quasigroup.WittPlane

/-! Adding one plane to an existing coordinate decomposition at the new index. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

variable {I W : Type v} [AddCommGroup W] [Module K W]

def insert (a : K × K) (x : V I K) : V (Option I) K :=
  (fun i => i.elim a.1 x.1,fun i => i.elim a.2 x.2)

def combine : ((K × K) × (V I K × W)) ≃ₗ[K] (V (Option I) K × W) where
  toFun z := (insert z.1 z.2.1,z.2.2)
  invFun z := ((z.1.1 none,z.1.2 none),((fun i => z.1.1 (some i),fun i => z.1.2 (some i)),z.2))
  left_inv _ := rfl
  right_inv z := Prod.ext (Prod.ext (funext fun i => by cases i <;> rfl)
    (funext fun i => by cases i <;> rfl)) rfl
  map_add' _ _ := Prod.ext (Prod.ext (funext fun i => by cases i <;> rfl)
    (funext fun i => by cases i <;> rfl)) rfl
  map_smul' _ _ := Prod.ext (Prod.ext (funext fun i => by cases i <;> rfl)
    (funext fun i => by cases i <;> rfl)) rfl

variable [Fintype I]

theorem pairing (s : Shape K) (a b : K × K) (x y : V I K) :
    s.form (insert a x) (insert b y) = Pair.plane s b a + s.form x y := by
  simp only [Shape.form,Shape.half,dotProduct,Fintype.sum_option,Function.comp_apply,
    insert,Option.elim_none,Option.elim_some,Pair.plane]
  ring

theorem refinement (a : K × K) (x : V I K) :
    singular (insert a x) = a.1 * a.2 + singular x := by
  rw [singular,dotProduct,Fintype.sum_option]
  rfl

end QIso.Polar

