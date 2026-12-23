import Quasigroup.ExplicitPositionProduct

/-! The same representation works before and after the translation layers. Choose its base before seeing the final position set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {C : Type w} [Group C]
    {X : Type z} [MulAction C X] {Z : Type t} {d a : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration

structure Uniform (C : Type w) [Group C] (A : I → Axis.{u}) (a n : ℕ) where
  rep : C →* Changes A
  inj : Function.Injective rep
  cover : ∀ (U : Type z) [Finite U] [MulAction C U], Nat.card U ≤ n →
    ∀ x : U, ∃ y : Points A a, ∀ g : C, rep g • y = y → g • x = x

namespace Uniform
variable {n : ℕ} (L : Uniform.{u,v,w,z} C A a n)

def useOn [Finite X] (small : Nat.card X ≤ n) : Model C X A a :=
  ⟨L.rep,L.inj,L.cover X small⟩

def act := MulAction.compHom (Tuple A) L.rep

theorem base [Fintype I] :
    letI := L.act
    Sims.Base (⊤ : Subgroup C) (MatrixMeet.first A) :=
  Sims.base_over L.rep (MatrixMeet.first A) L.inj (MatrixMeet.first_ok A)

end Uniform

namespace Linear
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
variable (K : I → Type u) [∀ i, Field (K i)] [∀ i, Finite (K i)]
    (N : I → Type r) [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
    [Fintype I] (b : I → ℝ) {n : ℕ}

def uniform (h : Range K N b a n) :
    Uniform.{max r u,v,max v r u,z} (SmallIndex.ProductGroup K N) (axes K N) a n where
  rep := joint (axes K N) (H := fun i => Matrix.SpecialLinearGroup (N i) (K i))
    (fun i => action (K i) (N i))
  inj := joint_inj _ (fun i => injective (K i) (N i))
  cover U _ _ small x := by
    haveI : Nonempty U := ⟨x⟩
    have h' : Range K N b a (Nat.card U) := by
      refine ⟨h.nonneg,h.rank,fun i => le_trans ?_ (h.index i),h.arity⟩
      exact Real.logb_le_logb_of_le (by exact_mod_cast (Finite.one_lt_card (α := K i)))
        (by exact_mod_cast (Nat.card_pos (α := U))) (by exact_mod_cast small)
    exact (model K N b h').supports x
end Linear

end QIso.ExplicitPosition

