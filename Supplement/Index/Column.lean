import Supplement.Recognition.LinearShear
import Supplement.Index.Stabilizers
import Supplement.ScalarCenter

/-!
# A degree lower bound from equal fixed point counts

If all nonidentity translations have equally many fixed points,
Burnside's identity makes their common support size a multiple of
the order of the translation group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Linear
open Module
universe u v w
variable {U : Type u} [AddCommGroup U] {X : Type v} [AddAction U X]

theorem support_bound [Finite U] [Finite X] {u : U} {x : X} (moves : u +ᵥ x ≠ x)
    (uniform : ∀ v : U, v ≠ 0 → ∃ e : X ≃ X, ∀ z, e (u +ᵥ z) = v +ᵥ e z) :
    Nat.card U ≤ Nat.card X := by
  letI := Fintype.ofFinite U
  letI := Fintype.ofFinite X
  letI (a : U) := Fintype.ofFinite (AddAction.fixedBy X a)
  letI := Fintype.ofFinite (Quotient (AddAction.orbitRel U X))
  let k := Fintype.card (AddAction.fixedBy X u)
  let d := Fintype.card X
  have small : k < d := by
    refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
    intro onto
    obtain ⟨⟨y,h⟩,rfl⟩ := onto x
    exact moves h
  have counts (a : U) :
      Fintype.card (AddAction.fixedBy X a) = k + if a = 0 then d-k else 0 := by
    by_cases z : a = 0
    · subst a
      have all : AddAction.fixedBy X (0 : U) = ⊤ := by
        ext y
        change (0 : U) +ᵥ y = y ↔ True
        simp
      rw [if_pos rfl,Nat.add_sub_of_le small.le,←Nat.card_eq_fintype_card,all]
      simp [d,Nat.card_eq_fintype_card]
    rw [if_neg z,add_zero]
    obtain ⟨e,m⟩ := uniform a z
    symm
    refine Fintype.card_congr (Equiv.subtypeEquiv e ?_)
    intro y
    change u +ᵥ y = y ↔ a +ᵥ e y = e y
    rw [←m,e.injective.eq_iff]
  have b := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup U X
  simp only [counts,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at b
  have dv : Fintype.card U ∣ d-k :=
    (Nat.dvd_add_right (dvd_mul_right (Fintype.card U) k)).mp (b.symm ▸ dvd_mul_left _ _)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt small) dv).trans (Nat.sub_le _ _)

end QIso.Supplement.Index.Linear

/-!
# Translations with a specified fixed hyperplane

A covector determines one column of transvections. The translation
group is the additive kernel of the covector. The permutation action
need not be transitive.
-/
namespace QIso.Supplement.Index.Linear
open Module
universe u v w
open Recognition Isometry Submodule
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite V]
  {f : Dual K V} {u : V}

theorem kernel_size (f : Dual K V) : finrank K V - 1 ≤ finrank K (LinearMap.ker f) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have d := f.finrank_range_add_finrank_ker
  have a := (LinearMap.range f).finrank_le
  rw [finrank_self] at a
  omega

theorem room {U : Submodule K V} (d : finrank K U < finrank K (LinearMap.ker f)) :
    ∃ v ∈ LinearMap.ker f, v ∉ U := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : FiniteDimensional K U := Module.Finite.of_finite
  obtain ⟨v,a,b⟩ := larger (inf_le_left : LinearMap.ker f ⊓ U ≤ LinearMap.ker f)
    ((Submodule.finrank_mono inf_le_right).trans_lt d)
  exact ⟨v,a,fun h => b ⟨a,h⟩⟩

variable [Finite K] (hi : 4 < finrank K V)

include hi in
theorem shear_inside (z : f u = 0) : shear u f z ∈ Special K V := by
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨g,e⟩ := transvection p hi u f z
  exact (LinearEquiv.ext e : g.val = shear u f z) ▸ g.property

def step (v : LinearMap.ker f) : Special K V := ⟨shear v.val f v.property,shear_inside hi _⟩

theorem step_apply (v : LinearMap.ker f) (x : V) : (step hi v).val x = x + f x • v.val := rfl

theorem step_zero (f : Dual K V) : step hi (0 : LinearMap.ker f) = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rw [step_apply,coe_zero,smul_zero,add_zero]
  rfl

theorem step_add (v w : LinearMap.ker f) : step hi (v+w) = step hi v * step hi w := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change _ = (step hi v).val ((step hi w).val x)
  rw [step_apply,step_apply,step_apply,coe_add,smul_add,map_add,map_smul,
    LinearMap.mem_ker.mp w.property,smul_zero,add_zero]
  abel

variable {X : Type w} (ρ : Special K V →* Equiv.Perm X)

def action (f : Dual K V) : AddAction (LinearMap.ker f) X where
  vadd v x := ρ (step hi v) x
  zero_vadd x := by
    change ρ (step hi (0 : LinearMap.ker f)) x = x
    rw [step_zero,map_one]; rfl
  add_vadd v w x := by
    change ρ (step hi (v+w)) x = ρ (step hi v) (ρ (step hi w) x)
    rw [step_add,map_mul]; rfl

theorem visible (faith : ρ.ker ≤ Subgroup.center (Special K V)) (nf : f ≠ 0)
    {v : LinearMap.ker f} (nv : v ≠ 0) : ∃ x, ρ (step hi v) x ≠ x := by
  by_contra! h
  obtain ⟨c,t⟩ := ((linear_separated hi).center_iff_scalar (step hi v)).mp
    (faith (show ρ (step hi v) = 1 from Equiv.Perm.ext h))
  have k : v.val ≠ 0 := fun e => nv (Subtype.ext e)
  have a := t v.val
  rw [step_apply,LinearMap.mem_ker.mp v.property,zero_smul,add_zero] at a
  have one : c = 1 := (smul_left_injective K k) (a.symm.trans (one_smul _ _).symm)
  apply nf
  ext x
  have b := t x
  rw [one,one_smul,step_apply] at b
  exact (smul_eq_zero.mp (add_eq_left.mp b)).resolve_right k

end QIso.Supplement.Index.Linear
