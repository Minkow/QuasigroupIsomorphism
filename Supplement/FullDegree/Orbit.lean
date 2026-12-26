import Supplement.FullDegree.Fixing
import Supplement.FullDegree.Binary
import Supplement.Index.Generators

/-!
# The character orbit in an arbitrary permutation action

Distinct vectors on the same level give distinct characters trivial
on some point stabilizer. The zero vector, if present,
corresponds to the trivial character. Counting these characters bounds the
degree, independently of primitivity or transitivity.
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
variable [Finite V] [Finite K] {X : Type w} [MulAction (Derived O) X]
  {Z : Type u} [CommGroup Z]
open Index

theorem orbit (hi : 9 ≤ finrank K V) (h : ¬ Flat O) [Finite Z] [Finite X]
    (c : PrimeLine Z) (χ : Support (group P) X Z) (n : χ.val ≠ 1) :
    15 * Nat.card K ^ (finrank K V - 3) ≤ 16 * Nat.card X := by
  obtain ⟨f,l,m,y,nz,r⟩ := vector P hi h χ.val c n
  have move (z : Shell P.residual y) :
      ∃ ψ : Support (group P) X Z, ∀ (j : group P) (v : R), Param P j.val v →
        ψ.val j = f (O.B z.val.val v.val) := by
    by_cases u : z.val = 0
    · obtain ⟨x,_⟩ := χ.property
      refine ⟨⟨1,x,fun _ _ => rfl⟩,fun _ v _ => ?_⟩
      have l0 : f 0 = 1 := mul_left_cancel
        (show f 0 * f 0 = f 0 * 1 by rw [←l,zero_add,mul_one])
      rw [u,Submodule.coe_zero,O.B.zero_left,l0]
      rfl
    obtain ⟨g,a,b,e⟩ := reach P hi nz ⟨z.val,u,z.property⟩
    have norm (k : Derived O) (hk : k ∈ group P) : g*k*g⁻¹ ∈ group P := by
      obtain ⟨u,s⟩ := data P ⟨k,hk⟩
      exact ⟨_,conjugate P a b s⟩
    obtain ⟨ψ,t⟩ := pull (H := group P) g norm χ
    refine ⟨ψ,fun j v s => ?_⟩
    let k : group P := ⟨_,norm j.val j.property⟩
    have u := r k _ (conjugate P a b s)
    have w : O.B y.val (g.val v.val) = O.B z.val.val v.val := by
      rw [←e,(inside O g.property).1]
    exact (t j k rfl).trans (u.trans (congrArg f w))
  choose j e using move
  have inj : Function.Injective j := by
    intro z w u
    apply Subtype.ext
    apply separates P.residual l m
    intro v
    obtain ⟨a,b⟩ := exists_param P hi v
    exact (e z a v b).symm.trans (u ▸ e w a v b)
  letI := Implementer.finiteLinear K V
  letI : Finite (group P →* Z) := Index.finiteHom
  have le := (Nat.card_le_card_of_injective j inj).trans (support_bound (group P) X c)
  have t := lower P.residual (rest_dim P hi) y
  rw [show finrank K V - 3 = finrank K R - 1 by rw [P.rank]; omega]
  exact t.trans (Nat.mul_le_mul_left _ le)

end QIso.Supplement.FullDegree
