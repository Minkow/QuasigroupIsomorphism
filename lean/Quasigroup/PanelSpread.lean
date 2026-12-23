import Quasigroup.PanelSlot

/-! Component predicates survive concatenation and repetition. This transports a single occurrence in the expanded grid to an old occurrence with the very same family of maps. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Plot Palette Concentration
universe u v w i j
variable {s t a b : Shape.{u}} {B C : Block.{u}} {L : Type v} {r W d p : ℕ}
  {η ζ : ℝ}
variable (P : Slot.{u,v} L → Prop)

def head : Move (B::s) (C::t) → (B.V ≃+ C.V)
  | .cons c _ => c
def tail : Move (B::s) (C::t) → Move s t
  | .cons _ e => e

def Every (e₀ : Move s t) (f : L → Move s t) := ∀ z, P (slot e₀ f z)

theorem append (e₀ : Move s t) (f : L → Move s t) (g₀ : Move a b) (g : L → Move a b)
    (u : Every P e₀ f) (v : Every P g₀ g) :
    Every P (parallel e₀ g₀) (fun i => parallel (f i) (g i)) := by
  induction e₀ with
  | nil =>
    have eq : f = fun _ => .nil := by funext i; cases f i; rfl
    rw [eq]
    exact v
  | @cons B C s t c e ih =>
    let d (i : L) := head (f i)
    let k (i : L) := tail (f i)
    have eq : f = fun i => .cons (d i) (k i) := by
      funext i
      unfold d k
      cases f i
      rfl
    rw [eq] at u ⊢
    have rest : Every P e k := by
      intro p
      simpa only [next] using u (.next p)
    intro p
    cases p with
    | here =>
      change P (slot (.cons c (parallel e g₀))
        (fun i => .cons (d i) (parallel (k i) (g i))) .here)
      rw [first]
      simpa only [first] using u .here
    | next p =>
      change P (slot (.cons c (parallel e g₀))
        (fun i => .cons (d i) (parallel (k i) (g i))) (.next p))
      rw [next]
      exact ih k rest p

theorem repeat_slots (e₀ : Move s t) (f : L → Move s t) (u : Every P e₀ f) :
    Every P (repeated e₀ r) (fun i => repeated (f i) r) := by
  induction r with
  | zero =>
    intro z
    change Focus [] at z
    cases z
  | succ r ih => exact append P e₀ f _ _ u ih

theorem spread (e₀ : Move s t) (f : L → Move s t) (u : Every P e₀ f) :
    Every P (gridMove e₀ r) (fun i => gridMove (f i) r) :=
  let y := repeat_slots (r := r) P e₀ f u
  append P _ _ _ _ y (append P _ _ _ _ y y)

theorem old (e₀ : Move s t) (p : Focus (layout s r)) :
    ∃ z : Focus s,
      slot (gridMove e₀ r) (fun e => gridMove e r) p = slot e₀ id z :=
  spread (fun M => ∃ z : Focus s, M = slot e₀ id z) e₀ id (fun z => ⟨z,rfl⟩) p

end QIso.Panel

