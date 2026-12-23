import Quasigroup.AxisPlaceTogether
import Quasigroup.AxisPlaceDraws

/-! Place three letters at once. The success probability is uniform in the target subgroup and each retained image still lies on its prescribed axis. -/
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

variable (D : Fin 3 → Lane N I W l q)

variable (sep : Apart D) (h : Ample (Fintype.card N) l d r b) (few : Fintype.card I ≤ 5)
    (size : Room d a r) (cop : q.Coprime l)

include sep size cop

theorem placed (J : Subgroup W) (g : Fin 3 → W) (pos : ∀ i, g i ∈ (D i).F.range)
    (ok : ∀ i, (D i).Success r J (g i)) :
    Placed J (turn (fun i => (D i).letter) (join g)) l q l d a r := by
  choose F hf using ok
  choose v hv using fun i => (hf i).2
  have pair : Separate F := by
    intro i j e x y
    apply Subtype.ext
    exact (sep i j e _ ((hf i).1 x) _ ((hf j).1 y)).eq
  rw [conjugate D sep g pos]
  exact ⟨v,fun i => (hv i).2,same size F pair (fun i => (hv i).1) cop⟩

include h few in
theorem triple [Finite W] :
    Wide (fun i => (D i).letter) l q l d a r (10800*b) := by
  let Y := Sample (ZMod l) I N
  let u := fun (i : Fin 3) => oneDraw (D i) h few
  let g := fun (z : Y × Y × Y) (i : Fin 3) => u i (asThree z i)
  apply widen (fun z => join (g z))
  intro J idx
  rw [show 10800*b = 3*(3600*b) by omega]
  refine (samples (fun i y => (D i).Success r J (u i y))
    (fun i => oneRate (D i) h few J idx)).mono ?_
  intro y ok
  exact placed D sep size cop J (g y) (fun i => belongs _ _ _ _) ok

end QIso.AxisPlace

