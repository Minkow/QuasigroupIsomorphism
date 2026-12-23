import Quasigroup.PrimaryPart

/-! Within a primary block an arbitrary positive cyclic output reduces injectively to one prime field. The conversion is by integer division. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]

open Cluster

variable [NeZero m] [NeZero p]

theorem digit_inj {x y : ZMod m} (h : p • x = 0) (e : p • y = 0) :
    digit p x = digit p y ↔ x = y := by
  constructor
  · intro a
    have k : p • (x-y) = 0 := by rw [smul_sub,h,e,sub_self]
    apply sub_eq_zero.mp
    apply (digit_zero k).mp
    rw [← add_right_cancel_iff (a := digit p y),← digit_add k e,sub_add_cancel,a,zero_add]
  exact congrArg _

abbrev Form (X : Type u) [AddCommGroup X] (m : ℕ) := X →+ X →+ ZMod m

variable (B : Form X m) (i : Key n)

omit [NeZero m] in
theorem left (x : V i X) (y : X) : field i • B x.val y = 0 := by
  change (field i • B x.val) y = 0
  rw [← map_nsmul,killed,map_zero]
  rfl

omit [NeZero m] in
theorem right (x : X) (y : V i X) : field i • B x y.val = 0 := by
  rw [← map_nsmul,killed,map_zero]

omit [NeZero m] in
theorem mixed {i j : Key n} (ne : i ≠ j) (x : V i X) (y : V j X) : B x.val y.val = 0 :=
  coprime_zero (apart ne) (left B i x _) (right B j _ y)

def compress : Form (V i X) (field i) :=
  AddMonoidHom.mk' (fun x : V i X =>
    AddMonoidHom.mk' (fun y : V i X => digit (field i) (B x.val y.val)) (by
      intro y z
      change digit _ (B x.val (y.val+z.val)) = _
      rw [map_add,digit_add (left B i x _) (left B i x _)])) (by
        intro x y
        apply AddMonoidHom.ext
        intro z
        change digit _ (B (x.val+y.val) z.val) = _
        rw [map_add,AddMonoidHom.add_apply,digit_add (left B i x _) (left B i y _)]
        rfl)

theorem recover (C : Form X m) (x y z w : V i X) :
    compress B i x y = compress C i z w ↔ B x.val y.val = C z.val w.val :=
  digit_inj (left B i x _) (left C i z _)

end QIso.Primary

