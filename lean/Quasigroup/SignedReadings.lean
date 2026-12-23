import Quasigroup.SignedMoment

/-! Each parameter supplies a rank-one reading. The entire interaction
of the two parameters is a single field-valued pairing. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable (P : Fin 6 ↪ I) {L N : Set (Side × I)}

def scan (s : Shape K) (d : Side) (i : I) : band K L →+ A I K :=
  AddMonoidHom.mk' (fun a => (atom d i).comp (signal s a.val)) (by
    intro a b
    apply AddMonoidHom.ext
    intro v
    change atom d i (signal s (a.val+b.val) v) =
      atom d i (signal s a.val v) + atom d i (signal s b.val v)
    rw [map_add,AddMonoidHom.add_apply,map_add])

theorem scan_apply (s : Shape K) (d : Side) (i : I) (a : band K L) (z : V I K) :
    scan s d i a z = atom d i (signal s a.val z) := rfl

def rim (s : Shape K) (d e : Side) (i j : I) : K →+ A I K :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun z => atom d i (x * twin s e j z))
    (by intro v w; simp only [map_add,mul_add])) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    change atom d i ((x+y) * twin s e j z) =
      atom d i (x * twin s e j z) + atom d i (y * twin s e j z)
    rw [add_mul,map_add])

def correction (s : Shape K) (d e : Side) (i j : I) :
    band K L →+ band K N →+ A I K :=
  AddMonoidHom.mk' (fun a => (rim s d e i j).comp
    ((signal s a.val).comp (band K N).subtype)) (by
    intro x y
    apply AddMonoidHom.ext
    intro b
    change rim s d e i j (signal s (x.val+y.val) b.val) =
      rim s d e i j (signal s x.val b.val) + rim s d e i j (signal s y.val b.val)
    rw [map_add,AddMonoidHom.add_apply,map_add])

theorem correction_apply (s : Shape K) (d e : Side) (i j : I) (a : band K L)
    (b : band K N) (z : V I K) :
    correction s d e i j a b z = atom d i (signal s a.val b.val * twin s e j z) := rfl

theorem correction_zero (s : Shape K) (d e : Side) (i j : I) {a : band K L}
    {b : band K N} (zero : signal s a.val b.val = 0) : correction s d e i j a b = 0 := by
  change rim s d e i j (signal s a.val b.val) = _
  rw [zero,map_zero]

def readings (P : Fin 6 ↪ I) (s : Shape K) (d e : Side) (L N : Set (Side × I)) :
    Slides (band K L) (band K N) (A I K) where
  i := unit d (P 2) d (P 0)
  j := unit e (P 5) e (P 3)
  d := scan s d (P 2)
  e := scan s e (P 5)
  h := correction s d e (P 2) (P 3)


end QIso.Signed
