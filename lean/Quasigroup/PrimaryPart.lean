import Quasigroup.EnergyPrime
import Quasigroup.ClusterResidue
import Quasigroup.DoublingSolver

/-! The primary pieces are intrinsic. Every additive endomorphism restricts to each piece. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]

abbrev Key (n : ℕ) := ↥(n.primeFactors)
def field (i : Key n) := i.val

instance (i : Key n) : Fact (field i).Prime := ⟨(Nat.mem_primeFactors.mp i.property).1⟩

theorem prime (i : Key n) : (field i).Prime := Fact.out

theorem divides (i : Key n) : field i ∣ n := (Nat.mem_primeFactors.mp i.property).2.1

theorem apart {i j : Key n} (e : i ≠ j) : (field i).Coprime (field j) :=
  (Nat.coprime_primes (prime i) (prime j)).mpr (fun h => e (Subtype.ext h))

def part (i : Key n) (X : Type u) [AddCommGroup X] : AddSubgroup X where
  carrier := {x | field i • x = 0}
  zero_mem' := smul_zero _
  add_mem' {x y} a b := (smul_add _ x y).trans ((congrArg₂ (·+·) a b).trans (zero_add _))
  neg_mem' {x} a := (smul_neg _ x).trans ((congrArg Neg.neg a).trans neg_zero)

abbrev V (i : Key n) (X : Type u) [AddCommGroup X] := ↥(part i X)

theorem killed (i : Key n) (x : V i X) : field i • x.val = 0 := x.property

instance (i : Key n) : Module (ZMod (field i)) (V i X) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext (killed i x))

def restrict (i : Key n) (L : X →+ Y) : V i X →+ V i Y where
  toFun x := ⟨L x.val,show field i • L x.val = 0 by rw [← map_nsmul,killed,map_zero]⟩
  map_zero' := Subtype.ext (map_zero L)
  map_add' x y := Subtype.ext (map_add L x.val y.val)

def aut (i : Key n) : AddAut X →* AddAut (V i X) where
  toFun a :=
    { restrict i a.toAddMonoidHom with
      invFun := restrict i a.symm.toAddMonoidHom
      left_inv := fun x => Subtype.ext (a.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (a.apply_symm_apply x.val) }
  map_one' := AddEquiv.ext fun _ => rfl
  map_mul' _ _ := AddEquiv.ext fun _ => rfl

theorem on_part (i : Key n) (a : AddAut X) (x : V i X) : (aut i a x).val = a x.val := rfl

theorem annihilate {x : X} (h : p • x = 0) (d : p ∣ m) : m • x = 0 := by
  obtain ⟨c,rfl⟩ := d
  rw [mul_comm,mul_smul,h,smul_zero]

theorem coprime_zero {x : X} (e : Nat.Coprime p m) (a : p • x = 0) (b : m • x = 0) : x = 0 :=
  Energy.bezout ⊥ e a b

end QIso.Primary

