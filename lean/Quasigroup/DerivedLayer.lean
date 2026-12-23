import Quasigroup.LastDerived
import Quasigroup.BasisExponent
import Quasigroup.TranslationSeries
import Quasigroup.DerivedList

/-! Build a translation layer from any normal subgroup given by a
list of generators and the uniform exponent bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

open Short Shifts Shifts.Board
variable {P : Finset ℕ} {d : ℕ} {V : List G} (cap : Cap P d)

def copied (T : List G) (gen : groupOf T = H) : List H := gen ▸ internal T

theorem copied_all (T : List G) (gen : groupOf T = H) :
    groupOf (copied T gen) = ⊤ := by
  subst H
  exact internal_all T

def layer [H.Normal] (T : List G) (gen : groupOf T = H)
    (power : ∀ g ∈ H, g^common P d = 1) :
    LayerData ⁅H,H⁆ H (P.card*d) where
  den := inferInstance
  num := inferInstance
  K := P
  indexing := inferInstance
  m := modes P d
  positive := cap.positive_mode
  coprime := cap.coprime
  abelian := {
    le := commutator_le_self H
    diff x y := by
      have h := commutator_mem_commutator x.property y.property
      rw [div_eq_mul_inv,mul_inv_rev,←mul_assoc]
      exact h
    power x := by
      change x.val ^ common P d ∈ _
      rw [power _ x.property]
      exact Subgroup.one_mem _
  }
  size := cap.sum
  elements := copied T gen
  gen := copied_all T gen

def snoc {e : ℕ} {H K N : Subgroup G} {t : ℕ} :
    Series e H K t → LayerData K N e → Series e H N (t+1)
  | .stop, a => .step a .stop
  | .step x s, a => .step x (snoc s a)

end QIso.Separation
