import Quasigroup.TranslationOrbit
import Quasigroup.ShiftAction

/-! A row is a homomorphism that vanishes on the stabilizer of
its chosen origin. No map identifying two different orbit groups
is needed when acting on the rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {X : Type w} [AddAction A X] [MulAction G X]
  {R : Type r} [AddCommGroup R] {Z : Type s} {n : ℕ}

structure Row (A : Type v) [AddCommGroup A] (X : Type w) [AddAction A X]
    (R : Type r) [AddCommGroup R] where
  pos : Names A X
  L : A →+ R
  ok : AddAction.stabilizer A (origin pos) ≤ L.ker

namespace Row
variable (i : Row A X R)

theorem ext {i j : Row A X R} (e : i.pos = j.pos) (h : ∀ a, i.L a = j.L a) : i = j := by
  have w : i.L = j.L := AddMonoidHom.ext h
  cases i; cases j
  cases e; cases w
  rfl

theorem equal_values {a b : A} (h : a +ᵥ origin i.pos = b +ᵥ origin i.pos) :
    i.L a = i.L b := by
  have m : -b+a ∈ AddAction.stabilizer A (origin i.pos) := by
    rw [AddAction.mem_stabilizer_iff,add_vadd,h,neg_vadd_vadd]
  have k := AddMonoidHom.mem_ker.mp (i.ok m)
  rw [map_add,map_neg,neg_add_eq_zero] at k
  exact k.symm

def value (x : X) := i.L (coord A x)

theorem argument (a : A) : i.value (a +ᵥ origin i.pos) = i.L a := by
  have t := coordinate (A := A) (a +ᵥ origin i.pos)
  rw [own,origin_name] at t
  exact i.equal_values t

@[simp] theorem value_origin : i.value (origin i.pos) = 0 := by
  simpa only [zero_vadd,map_zero] using i.argument 0

theorem shift {x : X} (m : name A x = i.pos) (a : A) :
    i.value (a +ᵥ x) = i.L a + i.value x := by
  obtain ⟨b,rfl⟩ := (name_fiber _ _).mp m
  rw [←add_vadd,i.argument,i.argument,map_add]

end Row

namespace Normalizer
variable (d : Normalizer G A X)

theorem inverse_fix (g : G) (i : Names A X) (a : A)
    (h : a +ᵥ origin (d.move g i) = origin (d.move g i)) :
    d.ρ g⁻¹ a +ᵥ origin i = origin i := by
  have w := (translated (d.move g i) (x := g • origin i) rfl a).mpr h
  have f := congrArg (fun x => g⁻¹ • x) w
  simpa only [d.act,inv_smul_smul] using f

def send (g : G) (i : Row A X R) : Row A X R where
  pos := d.move g i.pos
  L := i.L.comp (d.ρ g⁻¹).toAddMonoidHom
  ok := by
    intro a h
    exact i.ok (AddAction.mem_stabilizer_iff.mpr
      (d.inverse_fix g _ a (AddAction.mem_stabilizer_iff.mp h)))

theorem send_apply (g : G) (i : Row A X R) (a : A) :
    (d.send g i).L a = i.L (d.ρ g⁻¹ a) := rfl

theorem send_mul (g h : G) (i : Row A X R) : d.send (g*h) i = d.send g (d.send h i) := by
  refine Row.ext (d.moves g h i.pos).symm (fun a => ?_)
  rw [send_apply,send_apply,send_apply,mul_inv_rev,map_mul,AddAut.mul_apply]

theorem send_one (i : Row A X R) : d.send 1 i = i := by
  refine Row.ext (d.zero i.pos) (fun a => ?_)
  rw [send_apply,inv_one,map_one]
  rfl

end Normalizer
end QIso.Shifts
