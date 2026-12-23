import Quasigroup.AxisPlaceSingle

/-! A single planted block suffices for all three equal letters of a foreign-characteristic test. -/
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

open Function
variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]

variable (D : Lane N I W l q) (h : Ample (Fintype.card N) l d r b)
    (few : Fintype.card I ≤ 5)

variable [Finite W] [Fact p.Prime] (size : Room d a r)
    (cop : q.Coprime l) (ne : p ≠ l)

include h few size cop ne
theorem foreign : Wide (fun _ => D.letter) l q p d a r (3600*b) := by
  apply widen (oneDraw D h few)
  intro J idx
  refine (oneRate D h few J idx).mono ?_
  rintro y ⟨F,_,v,z,e⟩
  exact ⟨fun _ => v,fun _ => e,other size F (fun _ => z) cop ne⟩

end QIso.AxisPlace

