import Quasigroup.AxisPlaceSingle

/-! Three independent samples give a common trial for the whole ordered triple. The successful sets may be different on the three axes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisPlace
open Matrix AxisFrame AxisHold AxisScreen Cross
universe u v w
variable {G W : Type u} [Group G] [Group W] {l q p d a r b : ℕ}
    [Fact l.Prime] {t : Fin 3 → W}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 200000

variable {Y : Type v} [Finite Y] (P : Fin 3 → Y → Prop)

def asThree (z : Y × Y × Y) : Fin 3 → Y := ![z.1,z.2.1,z.2.2]

theorem samples (enough : ∀ i, draws Y (P i) b) :
    draws (Y × Y × Y) (fun z => ∀ i, P i (asThree z i)) (3*b) := by
  have h : draws (Y × Y) (fun y => P 1 y.1 ∧ P 2 y.2) (b+b) :=
    combine (enough 1) (fun _ s => (enough 2).mono fun _ t => ⟨s,t⟩)
  rw [show 3*b = b+(b+b) by omega]
  apply combine (enough 0)
  intro y s
  refine h.mono ?_
  intro z e i
  fin_cases i
  · exact s
  · exact e.1
  exact e.2

end QIso.AxisPlace

