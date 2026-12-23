import Quasigroup.LocalRows
import Quasigroup.BatchSeedClose

/-! Generate one subquasigroup of the product starting from the graph of an assigned row. Its two projections are exactly the two generated subtables. -/
set_option autoImplicit false
namespace QIso.RowGraph
open Glue Equiv Function
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
    (P : Table α) (Q : Table β) (e : α ≃ β) (A : Set α)
set_option maxHeartbeats 2800000

def pair : Table (α × β) where
  mul x y := (P.mul x.1 y.1, Q.mul x.2 y.2)
  left x := (P.left x.1).prodMap (Q.left x.2)
  right x := (P.right x.1).prodMap (Q.right x.2)

def seed : Set (α × β) := (fun x => (x,e x)) '' A
def graph := (pair P Q).gen (seed e A)

theorem projects (f : α → β) (h : ∀ x y, f (P.mul x y) = Q.mul (f x) (f y)) :
    f '' P.gen A = Q.gen (f '' A) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,p,rfl⟩
    apply p (f ⁻¹' Q.gen (f '' A)) _ (fun a ha => Q.seed _ ⟨a,ha,rfl⟩)
    intro a b ha hb
    change f (P.mul a b) ∈ Q.gen (f '' A)
    rw [h]
    exact Q.gen_closed _ ha hb
  apply Q.gen_le _ (Set.image_mono (P.seed _))
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  exact ⟨_,P.gen_closed _ ha hb,h _ _⟩

theorem left : Prod.fst '' graph P Q e A = P.gen A := by
  rw [graph,projects (pair P Q) P _ Prod.fst (fun _ _ => rfl),seed,Set.image_image]
  simp

theorem right : Prod.snd '' graph P Q e A = Q.gen (e '' A) := by
  rw [graph,projects (pair P Q) Q _ Prod.snd (fun _ _ => rfl),seed,Set.image_image]

theorem original {x : α} (h : x ∈ A) : (x,e x) ∈ graph P Q e A :=
  (pair P Q).seed _ ⟨x,h,rfl⟩

end QIso.RowGraph

