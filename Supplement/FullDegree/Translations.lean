import Supplement.FullDegree.Room
import Supplement.Index.PolarCenter

/-!
# The complete translation subgroup at a singular point

A parameter ranges over the orthogonal complement of a hyperbolic
plane. This includes any anisotropic summand. Only the scalar at
the singular point can survive in a commutator.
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

theorem singular_u : Singular O P.u := ⟨P.uu,P.qu⟩

theorem nz_u : P.u ≠ 0 := fun h => one_ne_zero (P.vu.symm.trans (by rw [h,O.B.zero_right]))

theorem left (z : R) : O.B P.u z.val = 0 := by
  have e := (P.part.orth _).mp z.property (1,0)
  change O.B ((1 : K) • P.u + (0 : K) • P.v) z.val = 0 at e
  rwa [one_smul,zero_smul,add_zero] at e

theorem right (z : R) : O.B P.v z.val = 0 := by
  have e := (P.part.orth _).mp z.property (0,1)
  change O.B ((0 : K) • P.u + (1 : K) • P.v) z.val = 0 at e
  rwa [one_smul,zero_smul,zero_add] at e

def Param (g : Derived O) (z : R) := ∃ c, Slide O P.u z.val c g.val

theorem product {g h : Derived O} {z w : R} (a : Param P g z) (b : Param P h w) :
    Param P (g*h) (z+w) := by
  obtain ⟨c,e⟩ := a
  obtain ⟨d,f⟩ := b
  exact ⟨_,e.mul f (singular_u P) (left P z) (left P w)⟩

def translations : Submonoid (Derived O) where
  carrier := {g | ∃ z, Param P g z}
  one_mem' := ⟨0,0,(zero_long O P.u).slide⟩
  mul_mem' := by
    rintro _ _ ⟨z,a⟩ ⟨w,b⟩
    exact ⟨_,product P a b⟩

variable [Finite V]

def group : Subgroup (Derived O) where
  toSubmonoid := translations P
  inv_mem' := by
    intro g h
    letI := Implementer.finiteLinear K V
    have e : g^(orderOf g - 1) = g⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv,← pow_succ,Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one]
    rw [← e]
    exact (translations P).pow_mem h _

theorem data (g : group P) : ∃ z, Param P g.val z := g.property

theorem class_two : Index.Two (group P) := by
  intro g h
  apply Subgroup.mem_center_iff.mpr
  intro j
  obtain ⟨z,a⟩ := data P g
  obtain ⟨w,b⟩ := data P h
  obtain ⟨u,t,f⟩ := data P j
  obtain ⟨c,l⟩ := product P a b
  obtain ⟨d,k⟩ := product P b a
  rw [add_comm w z] at k
  have e := l.difference k (singular_u P) (left P (z+w))
  rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_inv_rev,←mul_assoc] at e
  have p := e.slide.commutes (inside O j.val.property)
    (f.fixes P.uu (O.B.flip_zero (left P u))) (map_zero _)
  rw [commutatorElement_def]
  exact Subtype.ext (Subtype.ext p.eq)

end QIso.Supplement.FullDegree
