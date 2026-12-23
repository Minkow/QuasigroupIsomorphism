import Quasigroup.SparsePredict
import Quasigroup.NumberCodes

/-! A split presentation of a finite tuple. The group may have repeated slots, several primes or no slots. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts
universe u v w s t i j
variable {A : Type u} [AddCommGroup A] {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (e : A ≃+ (∀ i, V i))

def put (i : I) : V i →+ A := e.symm.toAddMonoidHom.comp (AddMonoidHom.single V i)

def get (i : I) : A →+ V i := AddMonoidHom.mk' (fun x => e x i) (by
  intro x y
  dsimp only
  rw [map_add,Pi.add_apply])

omit [Fintype I] in
theorem same (i : I) (x : V i) : get e i (put e i x) = x := by
  change e (e.symm (Pi.single i x)) i = x
  rw [AddEquiv.apply_symm_apply,Pi.single_eq_same]

omit [Fintype I] in
theorem other {i j : I} (h : j ≠ i) (x : V i) : get e j (put e i x) = 0 := by
  change e (e.symm (Pi.single i x)) j = 0
  rw [AddEquiv.apply_symm_apply,Pi.single_eq_of_ne h]

theorem total (x : A) : ∑ i, put e i (get e i x) = x := by
  change ∑ i, e.symm (Pi.single i (e x i)) = x
  rw [← map_sum,univ_sum_single,AddEquiv.symm_apply_apply]

theorem axis_ext {X : Type t} [AddCommGroup X] {f g : A →+ X}
    (h : ∀ i x, f (put e i x) = g (put e i x)) : f = g := by
  ext y
  rw [← total e y,map_sum,map_sum]
  exact sum_congr rfl fun i _ => h i _

theorem dual_ext {f g : Dual A} (h : ∀ i x, f (put e i x) = g (put e i x)) :
    f = g := by
  ext y
  rw [← total e y]
  suffices ∀ S : Finset I,
      f (∑ i ∈ S, put e i (get e i y)) = g (∑ i ∈ S, put e i (get e i y)) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,h i,ih]

end QIso.Assembly

