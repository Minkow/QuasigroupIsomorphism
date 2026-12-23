import Quasigroup.FlagRunExecute

/-! Positive-dimensional inputs start with one active piece. A zero-dimensional input contributes the empty flag. Every intermediate state still defines a genuine coset goal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}

def entire (B : Axis.{u}) : Flag B :=
  if h : (⊥ : Flat B) = ⊤ then ⟨[],h⟩ else
    ⟨[⟨⟨⊥,⊤,lt_of_le_of_ne bot_le h⟩,true⟩],⟨rfl,rfl⟩⟩

theorem entire_ok (B : Axis.{u}) (g : AddAut B.V) : accepts (entire B).entries g := by
  unfold entire
  split
  · exact fun _ m => (List.not_mem_nil m).elim
  apply accepts_single.mpr
  apply active_iff.mpr
  refine ⟨?_,fun _ _ => Submodule.mem_top⟩
  intro x m
  simpa only [Submodule.mem_bot,map_eq_zero_iff _ g.injective] using m

def start (A : I → Axis.{u}) : View A := ⟨fun i => entire (A i),1⟩

namespace View
variable (s : View A) (c e : X → Z)

omit [Fintype X] in
theorem unrestricted (g : Changes A) :
    (start A).solution c e g ↔ ScalarOrbit.Matches c e g := by
  refine ⟨And.right,fun k => ⟨?_,k⟩⟩
  exact fun _ => entire_ok _ _

def goal : Goal (Changes A) where
  source := s.flags.stabilizer ⊓ ScalarOrbit.stabilizer (Changes A) c
  accepts := s.solution c e
  cosets r m g := by
    refine and_congr ?_ ((ScalarOrbit.goal (Changes A) c e).cosets r m.2 g)
    have h := (initial s.flags.stabilizer).cosets (s.offset⁻¹*r) m.1 (s.offset⁻¹*g)
    rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at h
    exact h

end View

end QIso.FlagRun

