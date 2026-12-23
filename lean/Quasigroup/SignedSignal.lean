import Quasigroup.SignedCell
import Quasigroup.ParaShear

/-! The row picked out by the sesquilinear pairing. The coefficient map
on either half is an involution, including for a nontrivial field twist. -/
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

def signal (s : Shape K) : V I K →+ V I K →+ K :=
  AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun z => -s.form z b)
    (fun x y => by simp only [s.form_add,neg_add])) (by
    intro x y
    apply AddMonoidHom.ext
    intro v
    change -s.form v (x+y) = -s.form v x + -s.form v y
    rw [s.add_form,neg_add])

def weight (s : Shape K) : Side → K → K
  | pos => s.star
  | neg => fun x => -s.σ x

theorem weight_invol (s : Shape K) (d : Side) (x : K) :
    weight s d (weight s d x) = x := by
  cases d
  · exact s.star_star x
  simp [weight,s.invol]

theorem signal_atom (s : Shape K) (d : Side) (i : I) (x : K) (v : V I K) :
    signal s (atom d i x) v = weight s d x * row (opp d) i v := by
  have e (t : I → K) : s.half t 0 = 0 := by
    simpa using (half_axis s t i (0 : K))
  cases d
  · change -(s.half v.1 0 - s.η*s.half v.2 (Pi.single i x)) = s.η*s.σ x*v.2 i
    rw [e,half_axis]
    ring
  change -(s.half v.1 (Pi.single i x) - s.η*s.half v.2 0) = -s.σ x*v.1 i
  rw [e,half_axis]
  ring

omit [DecidableEq I] in
theorem signal_scale (s : Shape K) (a z : V I K) (x : K) :
    signal s a (x • z) = x * signal s a z := by
  change -s.form (x • z) a = x * -s.form z a
  simp only [Shape.form,Shape.half,Prod.smul_fst,Prod.smul_snd,smul_dotProduct,smul_eq_mul]
  ring

theorem remote (s : Shape K) (d e : Side) (ne : i ≠ j) (x y : K) :
    signal s (atom d i x) (atom e j y) = 0 := by
  rw [signal_atom,row_away _ _ ne,mul_zero]

theorem read_as_signal (s : Shape K) (d : Side) (i : I) (z : V I K) :
    signal s (atom (opp d) i (weight s (opp d) 1)) z = row d i z := by
  rw [signal_atom,weight_invol,opp_opp,one_mul]


end QIso.Signed
