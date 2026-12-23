import Quasigroup.BilinearTransport

/-! Adjoin one line and prescribe just its rank-one bilinear form.
This forces the old hyperplane to be invariant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Vector
open Module LinearMap Pairing
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {ι : Type w} {σ : Type t}

def group (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    Subgroup (End k (V × k))ˣ where
  carrier := {g | ∀ x y : V × k, (g.val x).2 * (g.val y).2 = x.2*y.2}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {g h} a b x y => (a (h.val x) (h.val y)).trans (b x y)
  inv_mem' := by
    intro g a x y
    have e := a ((g⁻¹).val x) ((g⁻¹).val y)
    rwa [Block.forward,Block.forward,eq_comm] at e

variable (g h : group k V)

def sign := (g.val.val (0,1)).2

def part : End k V := (LinearMap.fst _ V k).comp
  (g.val.val.comp (LinearMap.inl k V k))

theorem square : sign g * sign g = 1 :=
  (g.property (0,1) (0,1)).trans (one_mul _)

theorem last (x : V × k) : (g.val.val x).2 = sign g * x.2 := by
  have t := g.property (0,1) x
  change sign g * _ = 1*x.2 at t
  rw [one_mul] at t
  rw [← t,← mul_assoc,square,one_mul]

theorem fixed (x : V) : g.val.val (x,0) = (part g x,0) :=
  Prod.ext rfl ((last g (x,0)).trans (mul_zero _))

theorem compose_sign : sign (g*h) = sign g * sign h := last g (h.val.val (0,1))

theorem compose_part (x : V) : part (g*h) x = part g (part h x) := by
  change (g.val.val (h.val.val (x,0))).1 = _
  rw [fixed]
  rfl

def signed : End k V := sign g • part g

theorem signed_prod : signed (g*h) = signed g * signed h := by
  apply LinearMap.ext
  intro x
  simp only [signed,compose_sign,LinearMap.smul_apply,compose_part,End.mul_apply,
    map_smul,mul_smul]
  exact smul_comm _ _ _

theorem identity : signed (1 : group k V) = 1 := by
  apply LinearMap.ext
  intro x
  change (1:k) • x = x
  rw [one_smul]

def projection : group k V →* (End k V)ˣ where
  toFun g :=
    { val := signed g
      inv := signed g⁻¹
      val_inv := by rw [← signed_prod,mul_inv_cancel,identity]
      inv_val := by rw [← signed_prod,inv_mul_cancel,identity] }
  map_one' := Units.ext identity
  map_mul' g h := Units.ext (signed_prod g h)

end QIso.Congruence.Vector
