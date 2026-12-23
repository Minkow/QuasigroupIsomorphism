import Quasigroup.PanelProduct
import Quasigroup.PaletteAlternative

/-! Read target coordinates at the matching occurrences. The auxiliary map fixes their order but places no restriction on the transporter. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Plot Palette
universe u v w i j
variable {s t a b : Shape.{u}} {B C : Block.{u}} {L : Type v} {r W d p : ℕ}
  {η ζ : ℝ}
open Assembly
variable (e₀ e : Move s t)

def target := (e₀.act.symm.trans (product s)).trans
  (AddEquiv.piCongrRight (fun i => i.linear e₀))

def components (i : Focus s) : i.axis.V ≃+ (i.send e₀).axis.V :=
  i.rebase e (i.send e₀) (i.unique _ _)

theorem moving (i : Focus s) (x : Cell s) :
    atSlot (i.send e) (e.act x) = i.linear e (atSlot i x) := by
  induction e with
  | nil => cases i
  | @cons B C s t c e ih =>
    cases i with
    | here => rfl
    | next i => exact ih i (init B s x)

theorem reading (i : Focus s) (x : Cell t) :
    target e₀ x i = atSlot (i.send e₀) x := by
  obtain ⟨y,rfl⟩ := e₀.act.surjective x
  rw [moving]
  change i.linear e₀ (atSlot i (e₀.act.symm (e₀.act y))) = _
  rw [AddEquiv.symm_apply_apply]

theorem placed (i : Focus s) (x : Cell s) (j : Focus t) (q : i.send e = j) :
    atSlot j (e.act x) = i.rebase e j q (atSlot i x) := by
  subst j
  exact moving e i x

theorem aligns : Aligned (product s) (target e₀) e.act (components e₀ e) := by
  intro i x
  change target e₀ (e.act x) i = components e₀ e i (atSlot i x)
  rw [reading]
  exact placed e i x _ (i.unique _ _)

include e₀ in
theorem from_target (tgt : Small t d) (i : Focus s) : Fintype.card i.axis.V ≤ 2^d :=
  (Fintype.card_congr (i.linear e₀).toEquiv).le.trans (axis_size _ tgt)

end QIso.Panel

