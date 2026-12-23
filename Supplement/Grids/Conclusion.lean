import Supplement.Grids.Contract

/-!
# Search and structural verification starting at raw multiplication arrays

The two tables may be malformed. Any colors are still supplied on their
specified domains. The charges include validating both arrays and the
specified table-level counts. They do not charge bit implementations of
the primitives, construction of the color ranks or the size of a raw
serialization.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Equiv Schreier KnownBoard Latin AllOrders Verification
universe u v w t
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

namespace Grids
variable {n k : ℕ}

structure Evidence (D : Cut k) (law : Laws.{0} 40) (n : ℕ) : Prop where
  plain : Contract (tables D law) (Read.table D law)
    (fun P Q : Table (Fin n) => ¬ ∃ g, P.Iso Q g) (D.bound n)
  tagged : ∀ (a : Fin n × Fin n) (m : Mode),
    Contract (fun P Q => squares D law P Q a m) (fun P Q => Read.square D law P Q a m)
      (fun P Q => ¬ ∃ g, m.Rel P Q g) (D.bound n)
  extra : ∀ {I : Type w} (r : I → ℕ) {C : I → Type t}, (∀ i, r i ≤ k) →
    (∀ f h : Colors.Tables (Fin n) r C,
      Contract (fun P Q => coloredTables D law P Q r f h)
        (fun P Q => Read.coloredTable D law P Q r f h)
        (fun P Q => ¬ ∃ g, P.Iso Q g ∧ Colors.MatchesAll r f h g) (D.bound n)) ∧
    (∀ (a : Fin n × Fin n) (m : Mode) (f h : Colors.Tables (Point (Fin n)) r C),
      Contract (fun P Q => coloredSquares D law P Q a m r f h)
        (fun P Q => Read.coloredSquare D law P Q a m r f h)
        (fun P Q => ¬ ∃ g, m.Rel P Q g ∧ Colors.MatchesAll r f h g) (D.bound n))

theorem evidence {D : Cut k} {law : Laws.{0} 40} (hn : 0 < n)
    (result : Guarantees.{u,v,w,t} D law n) (check : Verification.Evidence.{w,t} D law n) :
    Evidence.{w,t} D law n := by
  constructor
  · exact contract check.plain hn (fun P Q => (result.table P Q).negative)
      (checked_grids result.table) (fun P Q => (result.table P Q).paid)
  · intro a m
    let h := fun P Q => result.square P Q a m
    exact contract (fun P Q => check.tagged P Q a m) hn (fun P Q => (h P Q).negative)
      (checked_grids h) (fun P Q => (h P Q).paid)
  intro I r C ar
  obtain ⟨tr,sr,_⟩ := result.withColors r (C := C) ar
  obtain ⟨t,s⟩ := check.extra r (C := C) ar
  constructor
  · intro f h
    exact contract (fun P Q => t P Q f h) hn (fun P Q => (tr P Q f h).solution.1)
      (fun P Q => (tr P Q f h).record) (fun P Q => (tr P Q f h).paid)
  intro a m f h
  exact contract (fun P Q => s P Q a m f h) hn (fun P Q => (sr P Q a m f h).solution.1)
    (fun P Q => (sr P Q a m f h).record) (fun P Q => (sr P Q a m f h).paid)

end Grids

theorem Inputs.grids (h : Inputs.{0}) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Guarantees.{u,v,w,t} (cutoff k) h.laws n ∧
    Verification.Evidence.{w,t} (cutoff k) h.laws n ∧
    Grids.Evidence.{w,t} (cutoff k) h.laws n ∧
    PrimeCuts.tableZ n Rebuilt.saving = orderCut n (10^12) := by
  obtain ⟨a,b,c⟩ := Inputs.withVerificationCounts.{u,v,w,t} h k hn
  exact ⟨a,b,Grids.evidence hn a b,c⟩

end QIso.Supplement
