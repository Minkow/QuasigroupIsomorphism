import Quasigroup.DeletedSearch

/-! A subspace of the deleted representation containing all low-rank
submodules for the stabilizer. Count one coordinate for the common value. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan.Deleted
open Module Gluing Short Finset
universe u v w r
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] {I : Type w} [Fintype I]
  {H : Subgroup G} {Q : Space p I →ₗ[ZMod p] V} {W : Submodule (ZMod p) V}
  {A : Finset I} {i j k l : I} {x : Space p I}


def plateau (p : ℕ) [Fact p.Prime] (A : Finset I) :
    Submodule (ZMod p) (Space p I) where
  carrier := {v | ∀ i ∉ A, ∀ j ∉ A, v.val i = v.val j}
  zero_mem' _ _ _ _ := rfl
  add_mem' hx hy i a j b := congrArg₂ (· + ·) (hx i a j b) (hy i a j b)
  smul_mem' c _ hx i a j b := congrArg (c * ·) (hx i a j b)

def entries (p : ℕ) [Fact p.Prime] (A : Finset I) (i : I) :
    plateau p A →ₗ[ZMod p] ((A → ZMod p) × ZMod p) where
  toFun z := (fun r => z.val.val r.val,z.val.val i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem plateau_rank (a : i ∉ A) (Q : Space p I →ₗ[ZMod p] V) :
    finrank (ZMod p) ((plateau p A).map Q) ≤ A.card + 1 := by
  have inj : Function.Injective (entries p A i) := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    funext j
    by_cases h : j ∈ A
    · exact congrFun (congrArg Prod.fst e) ⟨j,h⟩
    rw [x.property j h i a,y.property j h i a]
    exact congrArg Prod.snd e
  apply (Submodule.finrank_map_le _ _).trans
  apply (LinearMap.finrank_le_finrank_of_injective inj).trans
  rw [finrank_prod,finrank_pi,finrank_self,Fintype.card_coe]

end QIso.CyclicScan.Deleted
