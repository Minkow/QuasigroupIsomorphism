import Quasigroup.SmallMoveChain
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! The kernel on the generators under conjugation is the center. A conjugation-invariant pool of possible generators bounds every required orbit, even if the whole permutation group is much larger. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {S T W : List G} {b r k : ℕ}
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

structure Mark (G : Type u) where
  value : G
  deriving DecidableEq

instance marks : MulAction G (Mark G) where
  smul g x := ⟨g*x.value*g⁻¹⟩
  one_smul x := by
    change Mark.mk ((1:G)*x.value*1⁻¹) = x
    simp
  mul_smul g h x := by
    change Mark.mk (g*h*x.value*(g*h)⁻¹) = Mark.mk (g*(h*x.value*h⁻¹)*g⁻¹)
    simp [mul_assoc]

theorem marked (g x : G) : g • Mark.mk x = Mark.mk x ↔ x*g = g*x := by
  change Mark.mk (g*x*g⁻¹) = _ ↔ _
  rw [Mark.mk.injEq, mul_inv_eq_iff_eq_mul,eq_comm]

theorem center_test (S : List G) (g : G) :
    g ∈ (center (groupOf S)).map (groupOf S).subtype ↔
    g ∈ groupOf S ∧ ∀ x ∈ S.map Mark.mk, g • x = x := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x.property,?_⟩
    intro y m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    exact (marked x.val t).mpr (congrArg Subtype.val
      (mem_center_iff.mp hx ⟨t,subset_closure mt⟩))
  rintro ⟨h,t⟩
  refine ⟨⟨g,h⟩,mem_center_iff.mpr (fun x => Subtype.ext ?_),rfl⟩
  have a : groupOf S ≤ centralizer ({g} : Set G) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact mem_centralizer_iff.mpr (by
      rintro y (rfl : y = g)
      exact ((marked _ x).mp (t _ (List.mem_map_of_mem hx))).symm)
  exact (mem_centralizer_iff.mp (a x.property) g (Set.mem_singleton _)).symm

def stable (W : List G) := ∀ x ∈ W, ∀ g, g*x*g⁻¹ ∈ W

variable [DecidableEq G]

theorem marked_orbits (closed : stable W) (inside : ∀ x ∈ S, x ∈ W) :
    Orbits G (S.map Mark.mk) W.length := by
  intro x mx
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp mx
  have le : MulAction.orbit G (Mark.mk t) ⊆ ↑(W.map Mark.mk).toFinset := by
    rintro _ ⟨g,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,closed _ (inside t h) g,rfl⟩)
  have hle := Set.ncard_le_ncard le (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hle
  exact hle.trans ((List.toFinset_card_le _).trans_eq (List.length_map _))

def centralSize (member : G → List G → Bool) (b : ℕ) (S : List G) :=
  number member b S (S.map Mark.mk)

include ok in
theorem central_size [Finite G] (closed : stable W) (inside : ∀ x ∈ S, x ∈ W) :
    centralSize member W.length S = (center (groupOf S)).index := by
  have eq := price ok (marked_orbits closed inside) (center_test S)
  rw [Nat.card_congr ((center (groupOf S)).equivMapOfInjective (groupOf S).subtype
    (groupOf S).subtype_injective).symm.toEquiv] at eq
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := center (groupOf S)))
  exact eq.trans (center (groupOf S)).card_mul_index.symm

end QIso.SmallMove

