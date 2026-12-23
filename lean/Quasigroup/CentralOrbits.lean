import Quasigroup.AbelianCost

/-!
# A small action for a simple central quotient

No irreducible constituent, scalar field or projective representation
is needed. The quotient acts on the orbits of the center. A faithful
action of the whole group makes this quotient action nontrivial.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Equiv Subgroup Diagonal Overlap
universe u v
variable {G : Type u} [Group G] {X : Type v}

theorem central_faithful (ρ : G →* Perm X) (inj : Function.Injective ρ)
    (all : ∀ x g, ∃ z ∈ Subgroup.center G, ρ z x = ρ g x) :
    ∀ a b : G, a*b = b*a := by
  intro a b
  apply inj
  apply Perm.ext
  intro x
  obtain ⟨z,hz,ez⟩ := all x a
  obtain ⟨w,hw,ew⟩ := all x b
  rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,← ew,← ez,← Perm.mul_apply,
    ← Perm.mul_apply,← map_mul,← map_mul,mem_center_iff.mp hw a,mem_center_iff.mp hz b,
    map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,← ez,← ew,← Perm.mul_apply,
    ← Perm.mul_apply,← map_mul,← map_mul,mem_center_iff.mp hz w]

abbrev centralQuotient (G : Type u) [Group G] := G ⧸ Subgroup.center G

theorem central_degree [Finite X] (ρ : G →* Perm X) (inj : Function.Injective ρ)
    [IsSimpleGroup (centralQuotient G)] (na : Nonabelian (centralQuotient G)) :
    leastIndex (centralQuotient G) ≤ Nat.card X := by
  let Z := Subgroup.center G
  let P := Cells.system ρ Z
  let B := Cells.Index ρ Z
  letI : Finite B := Finite.of_surjective _ P.onto
  letI := Fintype.ofFinite B
  let d : centralQuotient G →* Perm B := QuotientGroup.lift Z P.act (Cells.inside ρ Z)
  have nontriv : d.ker ≠ ⊤ := by
    intro eq
    have orbit (x : X) (g : G) : ∃ z ∈ Subgroup.center G, ρ z x = ρ g x := by
      apply (Cells.same ρ Z _ _).mp
      have e : P.act g = 1 :=
        MonoidHom.mem_ker.mp (show QuotientGroup.mk' Z g ∈ d.ker by rw [eq]; trivial)
      rw [P.equiv,e,Perm.one_apply]
    obtain ⟨a,b,h⟩ := na
    obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective Z a
    obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective Z b
    exact h (by rw [← map_mul,← map_mul,central_faithful ρ inj orbit r s])
  have hi := (MonoidHom.ker_eq_bot_iff d).mp
    ((inferInstance : d.ker.Normal).eq_bot_or_eq_top.resolve_right nontriv)
  have le := leastIndex_action d hi
  rw [← Nat.card_eq_fintype_card] at le
  exact le.trans (Nat.card_le_card_of_surjective _ P.onto)

theorem center_small [Finite X] {G : Type u} [Group G] [Finite G]
    (ρ : G →* Perm X) (inj : Function.Injective ρ) [IsSimpleGroup (centralQuotient G)]
    (na : Nonabelian (centralQuotient G)) :
    indexMass G ≤ Real.logb 2 (Nat.card X) := by
  let Z := Subgroup.center G
  haveI : IsSolvable Z := isSolvable_of_comm (fun a b =>
    Subtype.ext (mem_center_iff.mp b.property _))
  rw [index_normal Z,index_soluble Z,zero_add,index_simple na]
  exact Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (leastIndex_pos (centralQuotient G)))
    (Nat.cast_le.mpr (central_degree ρ inj na))

end QIso.Factors
