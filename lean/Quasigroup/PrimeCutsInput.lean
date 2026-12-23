import Quasigroup.FinestSplitBound
import Quasigroup.PrimeCutsGap
import Quasigroup.IsolationExact
import Quasigroup.IsolationVisible
import Quasigroup.JointClassification

/-! One matrix projection in its original prime characteristic. The small action used for separation is the action before restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

structure Input (G : Type u) [Group G] where
  p : ℕ
  [prime : Fact p.Prime]
  X : Type u
  [group : Group X]
  view : G →* X
  onto : Function.Surjective view
  V : Type u
  [add : AddCommGroup V]
  [space : Module (ZMod p) V]
  [fin : FiniteDimensional (ZMod p) V]
  [act : DistribMulAction X V]
  faithful : Function.Injective (SmallSlot.action X V)

namespace Input
attribute [instance] prime group add space fin act
variable (D : Input G)

instance [Finite G] : Finite D.X := Finite.of_surjective _ D.onto
instance : Finite D.V := Module.finite_of_finite (ZMod D.p)

def d := finrank (ZMod D.p) D.V

theorem size : Nat.card D.V = D.p^D.d := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod D.p),Nat.card_zmod]
  rfl

theorem exp (x : D.V) : D.p • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod D.p),ZMod.natCast_self,zero_smul]

abbrev Answer (l : ℕ) := WideCut D.X D.p D.d l

theorem get [Finite G] (law : PrimitiveInput.{u} c)
    (r : 19 ≤ l) (b : needed c D.d ≤ l^2) : Nonempty (D.Answer l) :=
  Finest.wide_cut (law D.p) D.faithful le_rfl b r

theorem get_exact [Finite G] (law : ClassicalFacts.{u,u,u} c)
    (r : 19 ≤ l) (b : needed c D.d ≤ l^2) (h : 35*D.d ≤ l^2) :
    ∃ B : D.Answer l, B.cut.ambient = core D.p D.X := by
  obtain ⟨A⟩ := Finest.split_cut (law.primitive _) (law.graphs _) D.faithful le_rfl b h r
  exact ⟨A.wide,A.unchanged⟩

variable (B : D.Answer l)

def read : Projection G B.W where
  X := D.X
  view := D.view
  onto := D.onto
  cut := B.cut.domain
  q := B.cut.map
  full := B.cut.onto

theorem gap [Finite G] :
    Gap ((core D.p D.X).comap D.view) (D.read B).hidden :=
  Gap.preimage ⟨B.lower,B.upper⟩ D.view

theorem hidden (h : B.cut.ambient = core D.p D.X) :
    (D.read B).hidden = (core D.p D.X).comap D.view := by
  exact congrArg (Subgroup.comap D.view) h

theorem see (m : D.p^D.d ≤ 2^a) : (D.read B).Visible D.p a :=
  Projection.visible _ (SmallSlot.action D.X D.V) D.faithful D.exp (D.size.le.trans m)

end Input

end QIso.PrimeCuts

