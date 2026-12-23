import Quasigroup.FlagFrameProjection

/-! One active block at a time suffices for simultaneous lifting. Its representative is invisible on the rest of its own flag as well as on all other flags. -/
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

theorem away (j : F.Key) (a : AddAut (F.block j).V) {b : Mark (A j.1)}
    (m : b ∈ (F j.1).entries) (t : b ≠ j.2.val) : b.slot.Quiet (Slice.lift a) :=
  Slice.remote a b.slot (((F j.1).valid.ordered m (F.key_mem j)).resolve_left t)

def single (j : F.Key) (a : AddAut (F.block j).V) : F.stabilizer := by
  refine ⟨Pi.mulSingle j.1 (Slice.lift a), (F.member _).mpr ?_⟩
  intro i b m
  by_cases ih : i = j.1
  · subst i
    rw [Pi.mulSingle_eq_same]
    by_cases bh : b = j.2.val
    · subst b
      exact ⟨Slice.stable_lift a,fun h => by simp [F.key_live j] at h⟩
    exact allows_of_quiet (F.away j a m bh)
  rw [Pi.mulSingle_eq_of_ne ih]
  exact allows_of_quiet (Slice.quiet_one _)

theorem at_single (j : F.Key) (a : AddAut (F.block j).V) :
    F.diagonal (F.single j a) j = a := by
  apply AddEquiv.ext
  intro x
  change j.2.val.slot.read ((F.single j a).val j.1 (j.2.val.slot.write x)) = a x
  rw [show (F.single j a).val j.1 = Slice.lift a by simp only [single,Pi.mulSingle_eq_same]]
  exact DFunLike.congr_fun (Slice.arises a) x

theorem other (j : F.Key) (a : AddAut (F.block j).V) {k : F.Key} (h : k ≠ j) :
    F.diagonal (F.single j a) k = 1 := by
  apply (F.trivial _ _).mpr
  change k.2.val.slot.Quiet ((Pi.mulSingle j.1 (Slice.lift a) : Changes A) k.1)
  by_cases t : k.1 = j.1
  · obtain ⟨i,b⟩ := k
    change i = j.1 at t
    subst i
    rw [Pi.mulSingle_eq_same]
    exact F.away j a (F.key_mem ⟨_,b⟩) fun e => h (by
      have : b = j.2 := Subtype.ext e
      rw [this])
  rw [Pi.mulSingle_eq_of_ne t]
  exact Slice.quiet_one _

theorem onto [Fintype I] : Function.Surjective F.diagonal := by
  intro g
  change g ∈ F.diagonal.range
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro j
  refine ⟨F.single j (g j),?_⟩
  funext k
  by_cases e : k = j
  · subst k
    rw [Pi.mulSingle_eq_same,F.at_single]
  rw [Pi.mulSingle_eq_of_ne e,F.other j _ e]

end Atlas

end QIso.FlagFrame

