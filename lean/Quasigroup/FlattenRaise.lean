import Quasigroup.FlattenCondition

/-! Extend a child test by zero on the deleted slot. A commuting square and a left inverse give both implications, including on an empty child shape. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Flatten
open Plot Finset Fourier.Predictor
universe u v w a b c i j
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {Z : Type v}
  {X : Type a} {Y : Type b} {U : Type c} {V : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {m n k r : ℕ}
open Condition
open Catalog (padZero drop_pad)

structure Axis (X : Type a) (Y : Type b) [AddCommGroup X] [AddCommGroup Y] where
  put : X →+ Y
  get : Y →+ X
  drop : ∀ x, get (put x) = x

def axis (g : Chart s) : Axis (Cell g.domain) (Cell s) :=
  ⟨padZero g,g.read,drop_pad g⟩

variable (a : Axis X U) (b : Axis Y V) (e : U ≃+ V) (f : X ≃+ Y)

def raise : Condition X Y → Condition U V
  | .fail => .fail
  | .linear L M => linear (a.put.comp (L.comp a.get)) (b.put.comp (M.comp b.get))
  | .quad u q r => quad u (q.pull a.get) (r.pull b.get)

variable (i : ∀ x, e (a.put x) = b.put (f x)) (p : ∀ y, b.get (e y) = f (a.get y))

include i p in
theorem raised (c : Condition X Y) : Holds e (raise a b c) ↔ Holds f c := by
  cases c with
  | fail => rfl
  | linear L M =>
    simp only [raise,Holds,AddMonoidHom.comp_apply,i,p]
    refine ⟨fun v x => ?_,fun v y => congrArg b.put (v _)⟩
    have l := congrArg b.get (v (a.put x))
    rwa [b.drop,b.drop,a.drop] at l
  | quad u q r =>
    simp only [raise,Holds,Scalar.pull,Function.comp_apply,p]
    exact ⟨fun h x => by simpa only [a.drop] using h (a.put x),fun h y => h _⟩

theorem along_graph (e : Move s t) (g : Chart s)
    (L : List (Condition (Cell g.domain) (Cell (e.send g).domain))) :
    Meets e.act (L.map (raise (axis g) (axis (e.send g)))) ↔
      Meets (e.descend g).act L := by
  have w : Restriction.project e e g = e.descend g := by
    obtain ⟨h,u⟩ := Restriction.fixed e e g
    exact u.symm
  have u : ∀ x, e.act ((axis g).put x) = (axis (e.send g)).put ((e.descend g).act x) := by
    intro x
    simpa only [axis,w] using Catalog.pad_at e e g x
  have m := raised (axis g) (axis (e.send g)) e.act (e.descend g).act u (e.read g)
  constructor
  · intro h c v
    exact (m c).mp (h _ (List.mem_map.mpr ⟨c,v,rfl⟩))
  intro h c v
  obtain ⟨d,y,rfl⟩ := List.mem_map.mp v
  exact (m d).mpr (h d y)

end QIso.Flatten

