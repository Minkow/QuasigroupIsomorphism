import Quasigroup.AxisPlaceLane

/-! A sample on one axis of the given finite group. The same map works simultaneously for all target subgroups. -/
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

def oneDraw (h : Ample (Fintype.card N) l d r b) (few : Fintype.card I ≤ 5)
    (x : Sample (ZMod l) I N) : W :=
  D.F (spin D.frame (by rwa [Nat.card_zmod]) few x)

theorem belongs (x : Sample (ZMod l) I N) : oneDraw D h few x ∈ D.F.range := ⟨_,rfl⟩

variable [Finite W]
theorem oneRate (J : Subgroup W) (idx : J.index ≤ 2^d) :
    draws (Sample (ZMod l) I N) (fun y => D.Success r J (oneDraw D h few y)) (3600*b) := by
  obtain ⟨e⟩ : Nonempty (I ↪ Index r) :=
    Embedding.nonempty_of_card_le (by rw [count]; have := h.copies; omega)
  have m : (J.comap D.F).index ≤ 2^d := by
    rw [Subgroup.index_comap]
    exact (AxisScreen.index _ _).trans idx
  exact (many (by rwa [Nat.card_zmod]) D.frame few e (count r).le _ m).mono
    (fun _ v => D.success _ J e few v)

omit [Finite W] [Fact l.Prime] in
theorem widen {Y : Type} [Finite Y] [Nonempty Y] (f : Y → W)
    (ok : ∀ J : Subgroup W, J.index ≤ 2^d →
      draws Y (fun y => Placed J (turn t (f y)) l q p d a r) b) :
    Wide t l q p d a r b := by
  refine ⟨ULift.{u} Y,inferInstance,inferInstance,fun y => f y.down,fun J m => ?_⟩
  let P := fun y => Placed J (turn t (f y)) l q p d a r
  have inv : Function.Injective (fun y : {y // P y} =>
      (⟨ULift.up y.val,y.property⟩ : {x : ULift.{u} Y // P x.down})) := by
    intro x y e; exact Subtype.ext (congrArg (fun z => z.val.down) e)
  unfold draws
  rw [Nat.card_congr Equiv.ulift]
  exact (ok J m).trans (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ inv))

end QIso.AxisPlace

