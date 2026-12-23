import Quasigroup.FibreLinkSemantic

/-! Every node uses the same parameter budget, even after a split changes the base group. The semantic constructor keeps only elementary services abstract. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
open Glue.Family FibrePass
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
open FibreAction
variable {X : Type u} (t : Input C X n k) (A : Display C) (i : Mode)

structure Space (V : Family P) (a : ℕ) (b : V.Names → ℝ) (O : Type u) [Group O] where
  l : Limits
  cap : ∀ (C : Call V a b O) (i : Mode), l.Bounds C.G (Index V a i) (Index V a i)

def provided (w : Space V a b O) : Plan C i w.l :=
  ⟨w.cap C i,(graph C i).semantic,(graph C i).sound,Palette.semantic _ _⟩

end QIso.FibreLink

