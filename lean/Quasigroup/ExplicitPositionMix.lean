import Quasigroup.ExplicitPositionUniform

/-! A family of possibly different natural groups with one uniform position bound. Pad each factor locally and take a maximum over the arities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {C : Type w} [Group C]
    {X : Type z} [MulAction C X] {Z : Type t} {d a : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration

structure Factor (C : Type w) [Group C] (B : Axis.{u}) (n : ℕ) where
  rep : C →* AddAut B.V
  inj : Function.Injective rep
  slots : ℕ
  find : ∀ (U : Type z) [Finite U] [MulAction C U], Nat.card U ≤ n →
    ∀ x : U, Supported B rep slots x

variable {H : I → Type w} [∀ i, Group (H i)] {n : ℕ}
    (L : ∀ i, Factor.{u,w,z} (H i) (A i) n)

def mixed [Fintype I] (k : ∀ i, (L i).slots ≤ a+1) :
    Uniform.{u,v,max v w,z} (∀ i, H i) A a n where
  rep := joint A (fun i => (L i).rep)
  inj := joint_inj _ (fun i => (L i).inj)
  cover U _ _ t x := by
    let M : Model (∀ i, H i) U A a :=
      factors (H := H) (fun i => (L i).rep) (fun i => (L i).inj) _ k
        (fun y i => by
          letI := along H U i
          exact (L i).find U t y)
    exact M.supports x

theorem compare_degree {K : Type u} [Field K] [Finite K]
    [Finite X] (x : X) (small : Nat.card X ≤ n) :
    Real.logb (Nat.card K) (Nat.card X) ≤ Real.logb (Nat.card K) n := by
  haveI : Nonempty X := ⟨x⟩
  exact Real.logb_le_logb_of_le (by exact_mod_cast (Finite.one_lt_card (α := K)))
    (by exact_mod_cast (Nat.card_pos (α := X))) (by exact_mod_cast small)

def Linear.factor (K : Type u) [Field K] [Finite K] (N : Type v) [Fintype N] [DecidableEq N]
    {b : ℝ} (p : 0 ≤ b) (r : 200*(1+b) ≤ Fintype.card N)
    (idx : Real.logb (Nat.card K) n ≤ b*Fintype.card N) :
    Factor.{max u v,max u v,z} (Matrix.SpecialLinearGroup N K) (Linear.space K N) n where
  rep := Linear.action K N
  inj := Linear.injective K N
  slots := ⌊168*b⌋₊
  find _ _ _ small x := Linear.supported K N x p r ((compare_degree (K := K) x small).trans idx)

end QIso.ExplicitPosition

