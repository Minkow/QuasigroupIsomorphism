import Quasigroup.CatalogQuestions

/-! Zero insertion, unlike insertion along the graph, is independent of the unknown image of the graph coefficients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Fourier Plot Restriction
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}

def padZero : {s : Shape.{a}} → (g : Chart s) → Cell g.domain →+ Cell s
  | _, @Chart.last t C _ => (Chart.last (B := C) (0 : Cell t →+ C.V)).write
  | _, @Chart.old _ C g => pad C (padZero g)

theorem drop_pad (g : Chart s) (x : Cell g.domain) : g.read (padZero g x) = x := by
  induction g with
  | last L => rfl
  | @old t C g ih =>
    refine by_parts (B := C) (s := g.domain) (P := fun u =>
      (Chart.old (B := C) g).read (padZero (.old g) u) = u) ?_ x
    intro y z
    change join (g.read (padZero g y)) z = join y z
    rw [ih]

theorem pad_at (e₀ e : Move s t) (g : Chart s) (x : Cell g.domain) :
    e.act (padZero g x) = padZero (e₀.send g) ((project e₀ e g).act x) := by
  induction e₀ with
  | nil => cases g
  | @cons B C s t a e₀ ih =>
    cases e with
    | cons b e =>
      cases g with
      | last L =>
        change join (e.act x) (b 0) = join (e.act x) (0 : C.V)
        rw [map_zero]
      | old g =>
        let z := init B g.domain x
        let y := (along g.domain B x).2
        change join (e.act (padZero g z)) (b y) =
          join (padZero (e₀.send g) ((project e₀ e g).act z)) (b y)
        rw [ih]

theorem drop_at (e₀ e : Move s t) (g : Chart s) (x : Cell s) :
    (e₀.send g).read (e.act x) = (project e₀ e g).act (g.read x) := by
  induction e₀ with
  | nil => cases g
  | @cons B C s t a e₀ ih =>
    cases e with
    | cons b e =>
      cases g with
      | last L => rfl
      | old g =>
        change join ((e₀.send g).read (e.act (init B s x))) (b (along s B x).2) =
          join ((project e₀ e g).act (g.read (init B s x))) (b (along s B x).2)
        rw [ih]

abbrev Request (s : Shape.{a}) := Query (Cell s)

def answer (e : Move s t) := imageBy e.act

def up (g : Chart s) := extend (padZero g) g.read

def down (g : Chart s) := extend g.read (padZero g)

theorem round_trip (g : Chart s) (L : Request g.domain) : down g (up g L) = L :=
  retract (drop_pad g) L

theorem upward (e₀ e : Move s t) (g : Chart s) (L : Request g.domain) :
    answer e (up g L) = up (e₀.send g) (answer (project e₀ e g) L) :=
  commute (pad_at e₀ e g) (drop_at e₀ e g) L

end QIso.Catalog

