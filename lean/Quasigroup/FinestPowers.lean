import Quasigroup.FinestSeries

/-! A mixed displacement bound of length r gives exact unipotent exponent dividing every p-power at least r. This includes the zero-dimensional representation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing
variable (S : Series p G V)

namespace Series

def linear (p : ℕ) [Fact p.Prime] (V : Type u) [AddCommGroup V] [Module (ZMod p) V]
    (G : Type u) [Group G] [DistribMulAction G V] : G →* Module.End (ZMod p) V where
  toFun g := (DistribMulAction.toAddMonoidHom V g).toZModLinearMap p
  map_one' := by ext x; exact one_smul G x
  map_mul' g h := by ext x; exact mul_smul g h x

theorem power_word (g : G) (n : ℕ) (x : V) :
    ((linear p V G g - 1)^n) x = displace (List.replicate n g) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,List.replicate_succ]
    exact ih (g • x - x)

theorem in_char [Nontrivial V] : CharP (Module.End (ZMod p) V) p :=
  ((algebraMap (ZMod p) (Module.End (ZMod p) V)).charP_iff
    (FaithfulSMul.algebraMap_injective _ _) p).mp inferInstance

theorem unipotent (g : G) (h : ∀ i, ∀ y : (S.A i).V, g • y = y) {b : ℕ}
    (e : Fintype.card S.I ≤ p^b) (x : V) : (g^(p^b)) • x = x := by
  rcases subsingleton_or_nontrivial V with z|n
  · exact z.elim _ _
  letI : CharP (Module.End (ZMod p) V) p := in_char
  have t : (linear p V G g - 1)^(p^b) = 0 := by
    ext y
    rw [power_word]
    exact S.nil _ (fun u m => (List.mem_replicate.mp m).2.symm ▸ h)
      (by rw [List.length_replicate]; exact e) y
  rw [sub_pow_char_pow_of_commute p b (Commute.one_right _),one_pow,sub_eq_zero,
    ←map_pow] at t
  exact LinearMap.congr_fun t x

end Series

end QIso.Finest

