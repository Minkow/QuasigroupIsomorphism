import Quasigroup.SpecialTorsion
import Quasigroup.CutBundleOptimal

/-! Two incomparable central quotients. Each individual projection loses information and their joint kernel is trivial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Subgroup Moving Separation
universe u
variable {G : Type u} [Group G]

def exponent : Bool → ℕ
  | false => 2
  | true => 3

abbrev Factor (G : Type u) [Group G] (i : Bool) := G ⧸ torsion G (exponent i)

def twoMaps (G : Type u) [Group G] (i : Bool) : G →* Factor G i :=
  QuotientGroup.mk' _

theorem projects (G : Type u) [Group G] (i : Bool) : Function.Surjective (twoMaps G i) :=
  QuotientGroup.mk'_surjective _

theorem map_kernel (G : Type u) [Group G] (i : Bool) :
    (twoMaps G i).ker = torsion G (exponent i) := QuotientGroup.ker_mk' _

theorem maps_separate (x y : G) (a : ∀ i, twoMaps G i x = twoMaps G i y) : x = y := by
  have u (i : Bool) : x⁻¹*y ∈ torsion G (exponent i) := QuotientGroup.eq.mp (a i)
  have b : x⁻¹*y ∈ torsion G 2 ⊓ torsion G 3 := ⟨u false,u true⟩
  rw [two_three,mem_bot,inv_mul_eq_one] at b
  exact b

theorem same (q : Quasi G) (i : Bool) : Cut.scalar (twoMaps G) i = center G :=
  Cut.center_preimage (projects G i) q.perfect ((map_kernel G i).le.trans (subcenter _))

theorem targets (q : Quasi G) (i : Bool) : Quasi (Factor G i) :=
  Cut.descends (projects G i) q ((map_kernel G i).le.trans (subcenter _))

theorem insufficient (q : Quasi G) (a : torsion G 2 ≠ ⊥) (b : torsion G 3 ≠ ⊥)
    (J : Finset Bool) (e : Cut.Choice (twoMaps G) J) :
    ¬Function.Injective (Cut.sample (twoMaps G) J) := by
  intro inj
  have k := Cut.least_of_injective (twoMaps G) (fun i => .inr (targets q i))
    (projects G) q.perfect e inj
  have t : Cut.scalar (twoMaps G) false ≠ ⊤ := by
    rw [same q]
    intro z
    letI := q.simple
    obtain ⟨w,h⟩ := exists_ne (1 : G ⧸ center G)
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) w
    exact h ((QuotientGroup.eq_one_iff x).mpr (z.symm ▸ mem_top x))
  obtain ⟨j,hj,h⟩ := e.covers _ t
  have r (i : Bool) : torsion G (exponent j) ≤ torsion G (exponent i) := by
    exact (map_kernel G j).ge.trans ((k ⟨j,hj⟩ i (by rw [same q,same q])).trans
      (map_kernel G i).le)
  have u : torsion G (exponent j) = ⊥ :=
    bot_unique ((le_inf (r false) (r true)).trans two_three.le)
  cases j
  · exact a u
  exact b u

end QIso.Special

