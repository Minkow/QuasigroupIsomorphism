import Quasigroup.GraphCoverPositions

/-! One explicit recursion on arity for both sides. Its input is the relation and the ordered prime labels. No image choices occur in the recursion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k a b l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration
variable {s t : Shape.{u}} {B C : Block.{u}} {J : Type w}
    (H : Finset J)

def labels : {s t : Shape.{u}} → Move s t → (Focus s → ℕ) → Focus t → ℕ
  | _ , _, .cons _ _, p, .here => p .here
  | _ , _, .cons _ e, p, .next i => labels e (tail p) i

theorem labels_tail (b : B.V ≃+ C.V) (e : Move s t) (p : Focus (B::s) → ℕ) :
    tail (labels (.cons b e) p) = labels e (tail p) := by
  funext i
  rfl

def build (W T d : ℕ) : {s : Shape.{u}} → (Focus s → ℕ) → (Cell s → Prop) → Plan s
  | [], _, _ => .empty
  | _::_, p, P =>
    let M := list (fibers P) (p .here) W T d
    .step M (build W T d (tail p) (residual P M))

theorem make (p : Focus (B::s) → ℕ) (P : Cell (B::s) → Prop) :
    build W T d p P =
      Plan.step (list (fibers P) (p .here) W T d)
        (build W T d (tail p) (residual P (list (fibers P) (p .here) W T d))) := by
  rw [build]

theorem target (b : B.V ≃+ C.V) (e : Move s t) (p : Focus (B::s) → ℕ)
    (Q : Cell (C::t) → Prop) :
    build W T d (labels (.cons b e) p) Q =
      Plan.step (list (fibers Q) (p .here) W T d)
        (build W T d (labels e (tail p)) (residual Q (list (fibers Q) (p .here) W T d))) := by
  rw [make,labels_tail]
  rfl

end QIso.GraphCover

