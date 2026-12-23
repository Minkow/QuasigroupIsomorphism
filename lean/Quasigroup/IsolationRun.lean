import Quasigroup.IsolationAssembly
import Quasigroup.IsolationCompress
import Quasigroup.ExplicitPositionAll
import Quasigroup.ExplicitPositionRoute

/-! Data before a branch begins. Only the original base, generators and local membership tests are needed to obtain the restricted subgroup and its base. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Short Schreier Glue Shifts Carry Wiring Wiring.Copies ExplicitPosition
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type u} {J : I → Type u} {C : ∀ i, J i → Type u}
    [∀ i j, Group (C i j)] (B : ∀ i, Projection G (∀ j, C i j))
variable {A : Finset ℕ}
variable [Finite G] [Fintype I] [∀ i, Fintype (J i)]
   {B} {D : Board G} {m d n k w : ℕ} {X : Sigma J → Axis.{u}}
   {Y : Type v} [MulAction G Y] [Finite Y] [DecidableEq Y]
   {V : List Y} {S : List G}

structure Feasible (B : ∀ i, Projection G (∀ j, C i j)) (A : Finset ℕ) (a b : ℕ) : Prop where
  result : Result B
  mass : Nat.card G ≤ 2^a
  localInputs : Schedule (flat B) A (Fintype.card (Sigma J) * Corners.classCap b)

omit [Finite G] in
theorem Feasible.soluble (t : Feasible B A a b) : IsSolvable (flat B).ker :=
  flat_soluble B t.result

theorem Assembly.feasible {L : Sigma J → Type u} [∀ k, Group (L k)] [∀ k, Finite (L k)]
    {z : ∀ k, L k →* C k.1 k.2} {r : I → ℕ}
    (t : Assembly B r A a b z) : Feasible B A a b := by
  haveI := t.soluble
  refine ⟨t.result,t.mass,⟨fun k room => ?_⟩⟩
  exact t.data.endpoint room

structure Run (B : ∀ i, Projection G (∀ j, C i j)) (A : Finset ℕ) (X : Sigma J → Axis.{u}) (D : Board G)
    (V : List Y) (S : List G) (a b m d n k w : ℕ) where
  localData : Feasible B A a b
  base : Sims.Base (⊤ : Subgroup G) V
  degree : Nat.card Y ≤ m
  generators : groupOf S = ⊤
  cap : Cap A m
  order : List I
  complete : ∀ i, i ∈ order
  check : ∀ i, (B i).X → Bool
  detects : ∀ i g, check i g = true ↔ g ∈ (B i).cut
  list : ∀ i, ExplicitPosition.Factor.{u,u,u} (C i.1 i.2) (X i) n
  arity : ∀ i, (list i).slots ≤ k+1
  budget : Budget X k d
  first : D.weight (A.card*m) ≤ 2^w
  last : 2^(w*(81*(Fintype.card (Sigma J)*Corners.classCap b+1)^4)) ≤ n

namespace Run
variable (R : Run B A X D V S a b m d n k w)

def test (g : G) := R.order.all fun i => R.check i ((B i).view g)

omit [Finite G] [Finite Y] [DecidableEq Y] in
theorem test_iff (g : G) : R.test g = true ↔ g ∈ joint B := by
  simp only [test,List.all_eq_true,R.complete,true_implies,R.detects,
    joint,Subgroup.mem_iInf,Projection.domain,Subgroup.mem_comap]

def split : Tour (joint B) (∏ i, (B i).cut.index) :=
  traverse R.generators R.test_iff (Sims.decides R.degree R.base) R.localData.result.cost

def model : Uniform.{u,u,u,u} (∀ i : Sigma J, C i.1 i.2) X k n := mixed R.list R.arity

omit [Finite G] [Finite Y] [DecidableEq Y] in
include R in
theorem room : 2^(w*(81*(Fintype.card (Sigma J)*Corners.classCap b+1)^4)) ≤ n := by
  exact R.last

end Run

end QIso.Isolation

