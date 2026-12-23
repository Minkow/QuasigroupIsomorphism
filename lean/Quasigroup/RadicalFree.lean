import Quasigroup.OmegaProduct
import Quasigroup.Socle

/-!
# Factoring out the soluble radical

A maximal soluble normal subgroup suffices. The proof also gives
faithfulness of the action on the socle and perfectness of its atoms.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Socle Diagonal
universe u
variable {G H : Type u} [Group G] [Group H]

def Reduced (G : Type u) [Group G] : Prop :=
  ∀ A : Subgroup G, A.Normal → IsSolvable A → A = ⊥

theorem soluble_preimage (π : G →* H) [IsSolvable π.ker] (A : Subgroup H)
    [IsSolvable A] : IsSolvable (A.comap π) := by
  let i := Subgroup.inclusion (ker_le_comap π A)
  let f := (π.comp (A.comap π).subtype).codRestrict A (fun x => x.property)
  apply solvable_of_ker_le_range i f
  intro x hx
  exact ⟨⟨x.val,MonoidHom.mem_ker.mpr (congrArg (fun h : A => h.val)
    (MonoidHom.mem_ker.mp hx))⟩,rfl⟩

theorem reduced_quotient (G : Type u) [Group G] [Finite G] :
    ∃ (H : Type u) (_ : Group H) (_ : Finite H) (π : G →* H),
      Function.Surjective π ∧ IsSolvable π.ker ∧ Reduced H := by
  letI : Finite (Subgroup G) := Finite.of_injective
    (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let L := {N : Subgroup G | N.Normal ∧ IsSolvable N}
  obtain ⟨R,hR,maxR⟩ := (Set.toFinite L).exists_maximal
    ⟨⊥,inferInstance,inferInstance⟩
  obtain ⟨norm,sol⟩ := hR
  let π := QuotientGroup.mk' R
  have hπ : π.ker = R := QuotientGroup.ker_mk' R
  haveI : IsSolvable π.ker := hπ.symm ▸ sol
  have onto := QuotientGroup.mk'_surjective R
  refine ⟨G ⧸ R,_,inferInstance,π,onto,inferInstance,?_⟩
  intro A ha sa
  have le : A.comap π ≤ R := maxR ⟨ha.comap _,soluble_preimage π A⟩
    ((le_of_eq hπ.symm).trans (ker_le_comap π A))
  rw [← map_comap_eq_self_of_surjective (f := π) onto A]
  exact (Subgroup.map_eq_bot_iff _).mpr (le.trans (le_of_eq hπ.symm))

abbrev socle (G : Type u) [Group G] := selected 0 G

theorem atom_in_socle {A : Subgroup G} (ha : Atom A) : A ≤ socle G :=
  atom_le ha (fun h => (h rfl).elim)

theorem Reduced.derived (h : Reduced G) {A : Subgroup G} (ha : Atom A) :
    ⁅A,A⁆ = A := by
  letI := ha.normal
  apply le_antisymm (commutator_le_inf _ _ |>.trans inf_le_left)
  apply ha.minimal _ (commutator_normal _ _)
    ((commutator_le_inf _ _).trans inf_le_left)
  intro zero
  apply ha.nonzero
  apply h A ha.normal
  apply isSolvable_of_comm
  intro a b
  have e := commutator_mem_commutator a.property b.property
  rw [zero,mem_bot] at e
  exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp e)

theorem Reduced.no_abelian_image (h : Reduced G) [Nontrivial H]
    (q : socle G →* H) (hq : Function.Surjective q) : Nonabelian H := by
  by_contra! hc
  have comm (x y : H) : x*y = y*x := by
    by_contra ne
    exact hc ⟨x,y,ne⟩
  have le : socle G ≤ q.ker.map (socle G).subtype := by
    apply selected_le
    intro A ha _
    rw [← h.derived ha]
    apply commutator_le.mpr
    intro x hx y hy
    let a : socle G := ⟨x,atom_in_socle ha hx⟩
    let b : socle G := ⟨y,atom_in_socle ha hy⟩
    refine ⟨⁅a,b⁆,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (comm _ _)
  apply proper_kernel hq
  apply top_unique
  intro g _
  obtain ⟨x,hx,e⟩ := mem_map.mp (le g.property)
  exact (Subtype.ext e : x = g) ▸ hx

instance normal_socle (G : Type u) [Group G] : (socle G).Normal := selected_normal

abbrev onSocle (G : Type u) [Group G] : G →* MulAut (socle G) := MulAut.conjNormal

theorem Reduced.faithful [Finite G] (h : Reduced G) : Function.Injective (onSocle G) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  by_contra hz
  obtain ⟨A,le,ha⟩ := atom_inside (A := (onSocle G).ker) inferInstance hz
  apply ha.nonzero
  apply h A ha.normal
  apply isSolvable_of_comm
  intro a b
  have e := MonoidHom.mem_ker.mp (le a.property)
  let x : socle G := ⟨b.val,atom_in_socle ha b.property⟩
  have eq : a.val*b.val*a.val⁻¹ = b.val :=
    congrArg Subtype.val (show (onSocle G a.val) x = x by rw [e]; rfl)
  exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp eq)

end QIso.Factors
