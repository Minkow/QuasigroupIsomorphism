import Quasigroup.PrimaryAnswer
import Quasigroup.PrimaryCount

/-! Generator and interface counts for primary congruence. The doubled space sizes multiply exactly, even with empty factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable (sq : Squarefree n) (kill : ∀ x : X, n • x = 0)
open Flatten ScalarOrbit
variable (u : X ≃+ Y) (L : List (Condition X Y))
variable [Finite X]

include sq kill

theorem output : (solve u L n).number ≤ ∑ i : Key n, (Doubling.larger (tests u L i)).val.number := by
  letI : ∀ i : Key n, Finite (AddAut (V i X)) := fun i =>
    Finite.of_injective (fun a : AddAut (V i X) => (a : V i X → V i X))
      (fun _ _ e => AddEquiv.ext (congrFun e))
  rw [solve]
  split
  · exact Nat.zero_le _
  rw [Reply.pull_size _ (faithful sq kill) (product_ok u L n) (fun g _ => full sq kill g)]
  exact (Product.count _).trans (sum_le_sum fun _ _ => (Doubling.count _).le)

theorem volume :
    (∏ i : Key n, Nat.card (Doubling.D (field i) (V i X))) = Nat.card X ^ 2 := by
  simp_rw [Doubling.size]
  rw [prod_pow,← Nat.card_pi]
  exact congrArg (· ^ 2) (Nat.card_congr (join sq kill).toEquiv)

end QIso.Primary

