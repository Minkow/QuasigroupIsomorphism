import Quasigroup.JointProjectiveActions
import Quasigroup.WittObstruction

/-! Irreducibility removes the diagonal correction obstruction for every invariant reflexive pairing. Neither odd characteristic nor a nontrivial field automorphism is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Frames

namespace NaturalAction
variable {Q} {R : Subgroup Q.Marginal} (pos : 0 < Q.a)
  (irr : ¬ Reducible (Q.preimage R) p Q.X)
variable (big : 1 < Nat.card R)
  {K : Type v} [Field K] [Module K Q.X] (B : Sesqui.Form K Q.X)
open Polar.Symmetry

include irr big in
theorem additive_zero {D : Type t} [AddCommGroup D] (f : Q.X →+ D) (h : Fixed R f) (x : Q.X) :
    f x = 0 := by
  obtain ⟨g,r,y,n⟩ := Invariants.moves big
  have a : g.val y - y ∈ f.ker :=
    AddMonoidHom.mem_ker.mpr (by rw [map_sub,h _ r,sub_self])
  have st (u : Q.preimage R) (z : Q.X) (m : z ∈ f.ker) : u • z ∈ f.ker :=
    AddMonoidHom.mem_ker.mpr ((h (Q.singleMap u.val) u.property z).trans
      (AddMonoidHom.mem_ker.mp m))
  exact AddMonoidHom.mem_ker.mp (from_simple irr _ (sub_ne_zero.mpr n) f.ker st a x)

include irr big in
theorem balanced [Nontrivial Q.X] (h : Keeps R B.val) : ∀ x, obstruction B x = 0 :=
  additive_zero irr big _ (fun g u x => congrArg (QuotientAddGroup.mk' (values B))
    (h g u x x))

def Traditional (R : Subgroup Q.Marginal) : Prop :=
  ∃ (K : Type v) (_ : Field K) (_ : Module K Q.X) (_ : Finite K)
    (B : Sesqui.Form K Q.X) (q : Q.X → K), Over K R ∧ Keeps R B.val ∧ Fixed R q ∧
    (q = 0 ∨ (∀ (a : K) x, q (a•x) = a*a*q x) ∧
       ∀ x y, q (x+y) = q x+q y+B x y) ∧
    ∀ f g, Allowed (Q := Q) B.val q f → Allowed (Q := Q) B.val q g →
      ∃ a : R, ∀ x, a.val.val x = ⁅f,g⁆ x

include pos irr big in
theorem Traditional.form (t : Traditional R) : FormType R := by
  letI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  obtain ⟨F,d,m,v,U,q,l,h,w,c,z⟩ := t
  have a : ∃ O : Polar.Model F Q.X, O.B = U ∧ O.q = q := by
    rcases c with rfl|⟨s,t⟩
    · exact ⟨ordinary U (balanced irr big U h),rfl,rfl⟩
    exact ⟨refined U q s t,rfl,rfl⟩
  obtain ⟨O,rfl,rfl⟩ := a
  exact ⟨F,d,m,v,O,(standard_iff O).mpr ⟨l,fun g u x y => h g u y x,w,
    fun f g i j => z f g ⟨fun x y => i.1 y x,i.2⟩ ⟨fun x y => j.1 y x,j.2⟩⟩⟩

end NaturalAction

end QIso.Tensor.Problem
