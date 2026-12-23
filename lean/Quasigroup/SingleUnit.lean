import Quasigroup.StarComponents

/-! Units on separate factors. The injective embedding is multiplicative
and fills the other coordinates with ones. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks
open Congruence
universe u v w t
variable {I : Type u} [DecidableEq I] (E : I → Type v) [∀ i, Ring (E i)]

abbrev ProductUnits := (∀ i, E i)ˣ
abbrev put (i : I) := Units.map (MonoidHom.mulSingle E i)
abbrev get (i : I) := Units.map (Pi.evalMonoidHom E i)

theorem put_self (i : I) (a : (E i)ˣ) : (put E i a).val i = a.val := Pi.mulSingle_eq_same _ _

theorem put_off {i j : I} (a : (E i)ˣ) (ne : j ≠ i) : (put E i a).val j = 1 :=
  Pi.mulSingle_eq_of_ne ne _

omit [DecidableEq I] in
section
def pack (a : ∀ i, (E i)ˣ) : ProductUnits E where
  val i := (a i).val
  inv i := (a i)⁻¹.val
  val_inv := funext (fun i => Units.mul_inv (a i))
  inv_val := funext (fun i => Units.inv_mul (a i))

theorem get_pack (a : ∀ i, (E i)ˣ) (i : I) : get E i (pack E a) = a i := Units.ext rfl

theorem inv_eq (x y : ProductUnits E) {j : I} (e : x.val j = y.val j) :
    x⁻¹.val j = y⁻¹.val j := by
  have h : get E j x = get E j y := Units.ext e
  exact congrArg (fun a : (E j)ˣ => a⁻¹.val) h

theorem inverse_one (x : ProductUnits E) {j : I} (e : x.val j = 1) : x⁻¹.val j = 1 :=
  (inv_eq E x 1 e).trans (by rw [_root_.inv_one,Units.val_one]; rfl)

variable [StarRing (∀ i, E i)]

def dual : ProductUnits E →* ProductUnits E where
  toFun x := (star x)⁻¹
  map_one' := by rw [star_one,_root_.inv_one]
  map_mul' x y := by rw [star_mul,mul_inv_rev]

theorem dual_dual (x : ProductUnits E) : dual E (dual E x) = x := by
  change (star ((star x)⁻¹))⁻¹ = _
  rw [star_inv,star_star,inv_inv]

theorem unitary (x : ProductUnits E) : x ∈ Layer.exactGroup (∀ i, E i) ↔ dual E x = x := by
  change star x.val * x.val = 1 ↔ (star x)⁻¹ = x
  constructor
  · intro h
    have k : star x * x = 1 := Units.ext h
    exact inv_eq_of_mul_eq_one_right k
  intro e
  have h : star x * x = 1 := (congrArg (star x * ·) e.symm).trans (mul_inv_cancel _)
  exact congrArg Units.val h

end
end QIso.StarBlocks
