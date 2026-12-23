import Quasigroup.FlagFrameEnds

/-! Apply a test inside any active quotient. A mark can be located by its active key even with repeated primes and repeated dimensions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}
namespace Atlas
variable (F : Atlas A)
variable [Fintype I]
variable {t : ℝ} {i : I}

omit [Fintype I] in
theorem locate (j : F.Key) :
    ∃ l r : Row (A j.1), (F j.1).entries = l ++ (⟨j.2.val.slot,true⟩ :: r) := by
  obtain ⟨l,r,e⟩ := List.append_of_mem (F.key_mem j)
  exact ⟨l,r,by rw [e,← F.key_live j]⟩

theorem narrow (j : F.Key) {P : AddAut (F.block j).V → Prop}
    (test : j.2.val.slot.Test τ t P) :
    F.Narrow τ t (fun g => P (F.diagonal g j)) := by
  obtain ⟨l,r,e⟩ := F.locate j
  obtain ⟨M,c,b,u,a⟩ := test
  let L : Row (A j.1) := [⟨j.2.val.slot,true⟩]
  have h := (F j.1).valid
  rw [e] at h
  have valid : Chain ⊥ (l++M++r) ⊤ := (h.chop.1.append c).append h.chop.2
  have src : (F j.1).entries = l++L++r := by simp only [L,e,List.append_assoc,List.cons_append,
    List.nil_append]
  obtain ⟨H,s,i,k⟩ := F.edit src valid (show FlagBudget.Rule τ (row L) (row M) t from b)
    (fun g m => accepts_single.mpr (active_iff.mpr (u g m)))
  exact ⟨H,s,i,fun g => (k g).trans
    (a _ ((F.member g.val).mp g.property j.1 _ (F.key_mem j)).stable)⟩

end Atlas

end QIso.FlagFrame

