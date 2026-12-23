import Quasigroup.PanelWidth

/-! Read and reconstruct each occurrence. The product coordinates are a linear isomorphism even for the empty shape. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Plot Palette
universe u v w i j
variable {s t a b : Shape.{u}} {B C : Block.{u}} {L : Type v} {r W d p : ℕ}
  {η ζ : ℝ}

def atSlot : {s : Shape.{u}} → (i : Focus s) → Cell s → i.axis.V
  | _, @Focus.here B s, x => (along s B x).2
  | _, @Focus.next B s i, x => atSlot i (init B s x)

def assemble : (s : Shape.{u}) → ((i : Focus s) → i.axis.V) → Cell s
  | [], _ => 0
  | _::s, f => join (assemble s fun i => f (.next i)) (f .here)

theorem recover (x : Cell s) : assemble s (fun i => atSlot i x) = x := by
  induction s with
  | nil => exact (constant x).symm
  | cons B s ih =>
    change join (assemble s (fun i => atSlot i (init B s x))) (along s B x).2 = x
    rw [ih]
    rfl

theorem prescribed (u : (i : Focus s) → i.axis.V) (i : Focus s) :
    atSlot i (assemble s u) = u i := by
  induction i with
  | here => rfl
  | next j ih => exact ih (fun i => u (.next i))

theorem linear (i : Focus s) (x y : Cell s) :
    atSlot i (x+y) = atSlot i x + atSlot i y := by
  induction i with
  | here => rfl
  | @next B s i ih => exact ih (init B s x) (init B s y)

def product (s : Shape.{u}) : Cell s ≃+ ((i : Focus s) → i.axis.V) where
  toFun x i := atSlot i x
  invFun := assemble s
  left_inv := recover
  right_inv u := funext (prescribed u)
  map_add' x y := funext fun i => linear i x y

end QIso.Panel

