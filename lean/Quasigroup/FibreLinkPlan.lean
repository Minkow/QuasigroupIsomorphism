import Quasigroup.FibreLinkImage

/-! The projection interface asks for individual comparisons and color transport. The simultaneous projected coset is computed, including the empty answer. -/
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

structure Plan (C : Call V a b O) (i : Mode) (l : Limits) where
  cap : l.Bounds C.G (Index V a i) (Index V a i)
  entry : Matrix.Query C.G (Index V a i) (Index V a i)
  ok : (graph C i).Sound entry
  colors : Palette C.G l.slots

namespace Plan
variable {i} {l : Limits} (p : Plan C i l)

def run := Matrix.solve (Matrix.shorten A.base p.entry)
  (Matrix.retained A.base p.entry A.based p.ok) p.cap p.colors (keys t)
  (member A.base) (member_iff A.base A.based) (supported t i)

def result : FibreLeaf.Small (projected C i) :=
  let r := run t A p
  ⟨reduce A.base r.run.answer,
    fun g => (criterion t i g).symm.trans ((r.correct g).trans
      (Soluble.shrink_eq (member_iff A.base A.based) _ _).symm),
    small _ A.based _⟩

def jobs : ℕ := (Matrix.store (Matrix.shorten A.base p.entry) (keys t)).length +
    (run t A p).run.comparisons

theorem work : jobs t A p ≤ Nat.card (Index V a i)^2 + l.calls := by
  rw [jobs,Matrix.count,pow_two]
  exact Nat.add_le_add_left ((Nat.le_add_left _ _).trans (run t A p).small) _

theorem final : (run t A p).run.leaves ≤ l.leaves := (run t A p).final

end Plan

end QIso.FibreLink

