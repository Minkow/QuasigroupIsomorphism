import Quasigroup.JointFrameSlot
import Quasigroup.JointRootQuery
import Quasigroup.SignedRootList

/-! Root membership in the input group, including the identity condition on the complement. A lift from target images is compared on the entire original slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
  {I : Type v} [Fintype I] [DecidableEq I] {W : Type v} [AddCommGroup W] [Module K W]
  (R : Subgroup Q.Marginal) (b : Q.X ≃ₗ[K] V I K × W)
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

variable {R} (S : Twins.Generators R) (s : Shape K)

def imagesOf (z : RootLabel I K) (x : Q.X) : V I K × W :=
  (push s z.1 z.2.2.1 (atom z.2.1 z.2.2.2.1 z.2.2.2.2) (b x).1,(b x).2)

def moveTest (z : RootLabel I K) : Bool :=
  let q := imagesOf b s z
  let g := (Q.slotTrack.down R).request S.list (fun x => b.symm (q x))
  decide (∀ x : Q.X, b (g.val.val x) = q x)

theorem moveTest_iff (z : RootLabel I K) :
    moveTest b S s z = true ↔ ∃ g : R, ∀ x, b (g.val.val x) = imagesOf b s z x := by
  rw [moveTest,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨g,h⟩
  have l : (Q.slotTrack.down R).request S.list (fun x => b.symm (imagesOf b s z x)) = g := by
    apply Track.realizes
    · rw [S.generate]; trivial
    intro x
    change g.val.val x = b.symm (imagesOf b s z x)
    rw [←h,b.symm_apply_apply]
  rw [l]
  exact h

variable [Finite K]

def labels (I K : Type v) [Fintype I] [Finite K] : List (RootLabel I K) :=
  letI := Fintype.ofFinite K
  Finset.univ.toList

def inspectRoots := (labels I K).all fun z =>
  if z.2.2.1 = z.2.2.2.1 then true else moveTest b S s z

theorem inspectRoots_iff : inspectRoots b S s = true ↔ Roots b R s := by
  letI := Fintype.ofFinite K
  rw [inspectRoots,List.all_eq_true]
  constructor
  · intro h d e i j n x
    have l := h (d,e,i,j,x) (Finset.mem_toList.mpr (Finset.mem_univ _))
    dsimp only at l
    rw [if_neg n,moveTest_iff] at l
    exact l
  rintro h ⟨d,e,i,j,x⟩ _
  split
  · rfl
  rename_i n
  exact (moveTest_iff b S s _).mpr (h d e i j n x)

omit [DecidableEq I] [Field K] in
theorem labels_length : (labels I K).length = 4*(Fintype.card I)^2*Nat.card K := by
  letI := Fintype.ofFinite K
  have e : Fintype.card Side = 2 := by decide
  simp only [labels,Finset.length_toList,Finset.card_univ,RootLabel,Fintype.card_prod,e,
    Nat.card_eq_fintype_card]
  ring

end Frames

end QIso.Tensor.Problem
