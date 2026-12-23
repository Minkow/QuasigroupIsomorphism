import Quasigroup.VectorModelTests
import Quasigroup.VectorModelColors
import Quasigroup.VectorModelPaint
import Quasigroup.LayerBoard

/-! Construct the next board, with a direct enumeration and the same group action. Only tests of generator columns enter the graph construction. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {n : ℕ} [NeZero n] {G : Type u} [Group G] {X : Type u} [MulAction G X]
    [DecidableEq X] [Fintype X] {Z : Type t} [LinearOrder Z] {S : List G} {B : Deck X}
set_option maxHeartbeats 780000

variable {K : Type} {D : K → Type} [∀ k, AddCommGroup (D k)] [∀ k, DecidableEq (D k)]
    (c : Certified n B S) (φ : ∀ k, ZMod n →+ D k) (O : Deck K) (U : ∀ k, Deck (D k))
    (f h : X → Z)

structure Stage (G : Type u) [Group G] where
  board : Board G
  order : Deck board.X

def finite {Y : Type*} (A : Deck Y) : Fintype Y where
  elems := ⟨A.entries,A.once⟩
  complete := A.all

def run : Stage G :=
  let P := device c
  let T := points c φ O U
  let a := paint n B S f
  let b := paint n B S h
  let W := colors (PhaseScan.positions n B S) P φ a b
  ⟨⟨P.Points φ,finite T,inferInstance,W.1,W.2⟩,T⟩

theorem run_iff (g : G) :
    (run c φ O U f h).board.Match g ↔
      (device c).Coarse φ (paint n B S f) (paint n B S h) g :=
  coarse _ _ _ _ _ _

theorem fixed : (run c φ O U f h).board.Fixed (groupOf S) := by
  intro g m x
  obtain ⟨a,e⟩ := (layer c.image).offset g m
  exact (device c).kills φ ((layer c.image).fix g m) e x

theorem palette_bound (y : (run c φ O U f h).board.X) :
    (run c φ O U f h).board.source y < 2*Nat.card (PhaseScan.Index n B S) + 2 ∧
    (run c φ O U f h).board.target y < 2*Nat.card (PhaseScan.Index n B S) + 2 :=
  size _ _ _ _ _ y

end QIso.VectorModel

