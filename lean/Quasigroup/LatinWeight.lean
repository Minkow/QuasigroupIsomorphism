import Quasigroup.CellTable
import Quasigroup.TableWeight

/-!
# Autotopisms and role permutations

The group on the cells is faithful. The image on the three roles is
soluble, so its exact cost is zero even when the table has order one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Equiv
universe u
variable {G α : Type u} [Group G] {c : ℝ}

def cellAction (r b : G →* Perm α) : G →* Perm (α × α) where
  toFun x := (r x).prodCongr (b x)
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' x y := by rw [map_mul,map_mul]; rfl

theorem cell_faithful [Nonempty α] (P : Table α) (r b s : G →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x)) :
    Function.Injective (cellAction r b) := by
  intro x y e
  obtain ⟨a⟩ := ‹Nonempty α›
  have er : r x = r y := Equiv.ext fun t =>
    congrArg Prod.fst (DFunLike.congr_fun e (t,a))
  have eb : b x = b y := Equiv.ext fun t =>
    congrArg Prod.snd (DFunLike.congr_fun e (a,t))
  apply faithful x y er eb
  exact P.symbol_unique P a (acts x) (by rw [er,eb]; exact acts y)

theorem three_soluble : IsSolvable (Perm (Fin 3)) := by
  have hc : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]
    decide
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI := isCyclic_of_prime_card hc
  letI := IsCyclic.commGroup (α := alternatingGroup (Fin 3))
  apply solvable_of_ker_le_range (alternatingGroup (Fin 3)).subtype Perm.sign
  rw [range_subtype]
  exact le_rfl

theorem roles_free [Finite G] (τ : G →* Perm (Fin 3)) :
    omegaSum G = omegaSum τ.ker := by
  haveI := three_soluble
  haveI : IsSolvable (G ⧸ τ.ker) :=
    solvable_of_solvable_injective (QuotientGroup.kerLift_injective τ)
  rw [omega_normal τ.ker,omega_soluble (G ⧸ τ.ker),add_zero]

variable [Fintype α] [Nonempty α] [Finite G]

theorem autotopism_weight (P : Table α) (r b s : G →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x))
    (linear : ElementaryBound.{u} c) (hc : 0 ≤ c) (schreier : Schreier.{u}) :
    omegaSum G ≤ 2*(1+c)*(8*c+16)*Real.logb 2 (Fintype.card α) := by
  have h := table_weight P.cells (cellAction r b) (cell_faithful P r b s faithful acts)
    (fun x => P.cells_iso P (acts x)) linear hc schreier
  rw [Fintype.card_prod,← sq,Nat.cast_pow,Real.logb_pow] at h
  exact h.trans (le_of_eq (by push_cast; ring))

theorem paratopism_weight (P : Table α) (τ : G →* Perm (Fin 3))
    (r b s : τ.ker →* Perm α)
    (faithful : ∀ x y, r x = r y → b x = b y → s x = s y → x = y)
    (acts : ∀ x, P.Isotopy P (r x) (b x) (s x))
    (linear : ElementaryBound.{u} c) (hc : 0 ≤ c) (schreier : Schreier.{u}) :
    omegaSum G ≤ 2*(1+c)*(8*c+16)*Real.logb 2 (Fintype.card α) := by
  rw [roles_free τ]
  exact autotopism_weight P r b s faithful acts linear hc schreier

end QIso.Factors
