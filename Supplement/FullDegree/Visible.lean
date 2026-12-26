import Supplement.FullDegree.Orbit
import Supplement.ScalarCenter
import Supplement.ProjectiveLaw

/-!
# Visibility in the central quotient

A translation with a nonzero parameter cannot be scalar. Pull a
faithful permutation representation back through the center to
obtain a proper point stabilizer in the translation group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

variable (P : Pair O)
local notation "R" => P.part.rest
variable [Finite V] [Finite K] (hi : 11 ≤ finrank K V)
include hi

theorem visible : ∃ g : group P, g.val ∉ Subgroup.center (Recognition.Derived O) := by
  letI : FiniteDimensional K R := Module.Finite.of_finite
  letI : Nontrivial R := finrank_pos_iff.mp (lt_of_lt_of_le (by decide) (rest_dim P hi))
  obtain ⟨v,n⟩ := exists_ne (0 : R)
  obtain ⟨g,c,s⟩ := exists_param P hi v
  refine ⟨g,fun z => n ?_⟩
  obtain ⟨a,e⟩ := ((separated O (by omega)).center_iff_scalar g.val).mp z
  have p := s.fixes P.uu (O.B.flip_zero (left P v))
  have u : a = 1 := smul_left_injective K (nz_u P)
    ((e P.u).symm.trans (p.trans (one_smul K _).symm))
  apply P.residual.B.reg
  intro w
  by_contra r
  have k := s.perp (left P w)
  rw [e,u,one_smul] at k
  have z := add_left_cancel (k.symm.trans (add_zero _).symm)
  exact (smul_ne_zero (mul_ne_zero ((map_ne_zero O.s.σ).mpr (eta_ne _)) r) (nz_u P)) z

theorem nonflat (h : ¬ Flat O) {X : Type w} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    15 * Nat.card K ^ (finrank K V - 3) ≤ 16 * Nat.card X := by
  obtain ⟨P⟩ := PolarIndex.pair O (by omega)
  letI := Implementer.finiteLinear K V
  let π := QuotientGroup.mk' (Subgroup.center (Recognition.Derived O))
  letI := MulAction.compHom X (ρ.comp π)
  obtain ⟨g,n⟩ := visible P hi
  have b : ∃ x : X, MulAction.stabilizer (group P) x ≠ ⊤ := by
    by_contra! t
    apply n
    apply (QuotientGroup.eq_one_iff g.val).mp
    apply k
    rw [map_one]
    exact Equiv.Perm.ext (fun x => show g ∈ MulAction.stabilizer (group P) x by
      rw [t]; trivial)
  obtain ⟨x,s⟩ := b
  obtain ⟨Z,_,_,c,χ,a⟩ := Index.find (class_two P) x s
  exact orbit P hi h c χ a

end QIso.Supplement.FullDegree
