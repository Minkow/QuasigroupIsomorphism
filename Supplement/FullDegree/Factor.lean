import Supplement.FullDegree.Dual
import Supplement.FullDegree.Scalar

/-!
# Characters of the translation subgroup

A character is constant on elements with the same translation
parameter. It therefore comes from a vector in the complementary
space, detected through a nontrivial character of the field.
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
variable [Finite V] [Finite K] (hi : 11 ≤ finrank K V) (h : ¬ Flat O)
  {Z : Type u} [CommGroup Z] (χ : group P →* Z)
include hi h

theorem long_kernel {g : group P} {t : K} (s : Long O P.u t g.val.val) : χ g = 1 := by
  have m := s.admits (singular_u P) (nz_u P) (inside O g.val.property)
  obtain ⟨a,b,r⟩ := central_commutator P hi h m
  have e : g = ⁅a,b⁆ :=
    Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => (s v).trans (r v).symm))
  rw [e,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]

theorem constant {g k : group P} {z : R} (a : Param P g.val z) (b : Param P k.val z) :
    χ g = χ k := by
  obtain ⟨t,s⟩ := a
  obtain ⟨u,r⟩ := b
  have f := long_kernel P hi h χ (g := g*k⁻¹)
    (s.difference r (singular_u P) (left P z))
  rwa [map_mul,map_inv,mul_inv_eq_one] at f

theorem vector [Finite Z] (c : Index.PrimeLine Z) (n : χ ≠ 1) :
    ∃ f : K → Z, Index.AdditiveLabel f ∧ (∃ a, f a ≠ 1) ∧
      ∃ y : R, y ≠ 0 ∧ ∀ (g : group P) (w : R), Param P g.val w → χ g = f (O.B y.val w.val) := by
  choose j r using exists_param P hi
  let ψ (v : R) := χ (j v)
  have e (g : group P) (v : R) (a : Param P g.val v) : χ g = ψ v :=
    constant P hi h χ a (r v)
  have s (v w : R) : ψ (v+w) = ψ v * ψ w :=
    (e (j v * j w) (v+w) (product P (r v) (r w))).symm.trans (map_mul χ _ _)
  have b : ∃ v, ψ v ≠ 1 := by
    by_contra! m
    apply n
    ext g
    obtain ⟨z,t⟩ := data P g
    exact (e g z t).trans (m z)
  obtain ⟨f,k,l,y,a,t⟩ := dual P.residual c ψ s b
  exact ⟨f,k,l,y,a,fun g w u => (e g w u).trans (t w)⟩

end QIso.Supplement.FullDegree
