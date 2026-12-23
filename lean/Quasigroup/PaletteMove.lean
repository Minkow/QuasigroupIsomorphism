import Quasigroup.PaletteCount

/-! A true transporter carries a fixed failed row to the corresponding pullback on the target. The target does not run the source selection rule. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Finset Plot
universe u v w i j z
variable {s t : Shape.{u}} {B C : Block.{u}} {Y : Type v} [DecidableEq Y]
  {K r W l d : ℕ}

theorem same_image {X : Type i} {Z : Type j} [Fintype X] [Fintype Z]
    (E : X ≃ Z) (f : X → Y) (g : Z → Y) (h : ∀ x, g (E x) = f x) :
    observed g = observed f := by
  ext y
  simp only [observed,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨u,rfl⟩
    obtain ⟨x,rfl⟩ := E.surjective u
    exact ⟨x,(h x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨E x,h x⟩

namespace Focus

def send : {s t : Shape.{u}} → Focus s → Move s t → Focus t
  | _, _, .here, .cons .. => .here
  | _, _, .next p, .cons _ e => .next (p.send e)

def linear : {s t : Shape.{u}} → (p : Focus s) → (e : Move s t) →
    p.axis.V ≃+ (p.send e).axis.V
  | _, _, .here, .cons b _ => b
  | _, _, .next p, .cons _ e => p.linear e

def nameMap : {s t : Shape.{u}} → (p : Focus s) → (e : Move s t) →
    p.Names ≃ (p.send e).Names
  | _, _, .here, .cons .. => Equiv.refl _
  | _, _, .next p, .cons d e => d.toEquiv.prodCongr (p.nameMap e)

theorem same_depth (p : Focus s) (e : Move s t) : (p.send e).depth = p.depth := by
  induction e with
  | nil => cases p
  | cons _ _ h =>
    cases p with
    | here => rfl
    | next p => exact congrArg Nat.succ (h p)

theorem unique (p : Focus s) (e g : Move s t) : p.send e = p.send g := by
  induction e with
  | nil => cases p
  | cons _ _ h =>
    cases g with
    | cons _ _ =>
      cases p with
      | here => rfl
      | next p => exact congrArg Focus.next (h p _)

theorem related (p : Focus s) (e : Move s t) (f : Cell s → Y) (g : Cell t → Y)
    (h : ∀ x, g (e.act x) = f x) (x : p.Names) (a : p.axis.V) :
    (p.send e).table g (p.nameMap e x) (p.linear e a) = p.table f x a := by
  induction e with
  | nil => cases p
  | @cons B C s t d e ih =>
    cases p with
    | here =>
      exact same_image e.act.toEquiv (slice f a) (slice g (d a))
        (fun y => h (join y a))
    | next p =>
      change B.V × p.Names at x
      exact ih p (slice f x.1) (slice g (d x.1)) (fun y => h (join y x.1)) x.2 a

theorem change (p : Focus s) (e : Move s t) (f : Cell s → Y) (g : Cell t → Y)
    (h : ∀ x, g (e.act x) = f x) (x : p.Names) (D : Finset (Finset Y)) :
    Energy.carries (p.linear e).toEquiv (p.read f x D)
      ((p.send e).read g (p.nameMap e x) D) := by
  intro z
  simp only [read,pull,mem_filter,mem_univ,true_and]
  exact iff_of_eq (congrArg (fun S => S ∈ D) (related p e f g h x z))
end Focus

end QIso.Palette

