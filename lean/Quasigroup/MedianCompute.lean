import Quasigroup.MedianRead
import Quasigroup.MedianFast

/-! Search from any member of the component. Every member supplies the same center on the full product, including mixed-characteristic inputs. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y]
  {U : AddSubgroup (X × Y)} {P : Finset (X × Y)} {xs : List X}
variable [Fintype Y] {ys : List Y} {K : ℕ} {F : Finset (X →+ Y)} {L : X →+ Y}

open Cluster

def points (L : X →+ Y) : Finset (X × Y) := univ.image fun x => (x,L x)

omit [Fintype Y] in
theorem points_exact (L : X →+ Y) : Names (points L) L.graph := by
  rintro ⟨x,y⟩
  simp [points,AddMonoidHom.mem_graph]

def Bounded (F : Finset (X →+ Y)) (K : ℕ) :=
  ∀ f ∈ F, ∀ g ∈ F, volume (f-g) ≤ K

def compute (F : Finset (X →+ Y)) (L : X →+ Y) (xs : List X) (ys : List Y) (K : ℕ) :=
  quick F points (xs.product ys) (points L) (bits (K^4))

noncomputable def middle (F : Finset (X →+ Y)) :=
  center F AddMonoidHom.graph

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
theorem near {f : X →+ Y} (h : f ∈ F) (bound : Bounded F K) :
    ∀ g ∈ F, gap f.graph g.graph ≤ K^2 := by
  intro g j
  rw [graph_gap]
  exact Nat.pow_le_pow_left (bound _ h _ j) _

omit [DecidableEq X] [DecidableEq Y] in
theorem center_near (h : L ∈ F) (bound : Bounded F K) :
    gap (middle F) L.graph ≤ K^4 := by
  unfold middle
  rw [show K^4 = (K^2)^2 by ring]
  exact close (F := F) (V := L.graph) (S := AddMonoidHom.graph)
    ⟨L,h⟩ (near h bound) (canonical F AddMonoidHom.graph).1

theorem computes (h : L ∈ F) (bound : Bounded F K)
    (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys) :
    Names (compute F L xs ys K) (middle F) := by
  have full : ∀ z : X × Y, z ∈ xs.product ys := fun z =>
    List.mem_product.mpr ⟨fx _,fy _⟩
  refine quick_exact full (points_exact L) (fun f _ => points_exact f) ⟨L,h⟩
    (near h bound) ?_
  rw [← pow_mul,show 2*2=4 by decide]
  exact ceiling _

end QIso.Median

