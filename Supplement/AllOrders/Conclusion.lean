import Supplement.AllOrders.Groups

/-!
# Uniform search and structural rejection records at all positive orders

The choice of threshold and the prefactor depend only on the fixed arity
bound. No threshold, ranking algorithm or bit-cost bound is computed by
this theorem. The local finite-group hypotheses are still explicit.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement
open Equiv Schreier KnownBoard Latin
universe u v w t
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

namespace AllOrders
variable {n k : ℕ}

def cutoff (k : ℕ) : Cut k := Classical.choice (cut_exists k)

structure Guarantees (D : Cut k) (law : Laws.{0} 40) (n : ℕ) : Prop where
  table : ∀ P Q : Table (Fin n),
    Correct (tables D law P Q) (Stack.target P Q) (Mode.childLimit n) (D.bound n)
  square : ∀ (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode),
    Correct (squares D law P Q a m) (m.goal P Q) (Mode.finalLimit n) (D.bound n)
  group : ∀ {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃ Fin n) (d : H ≃ Fin n),
    GroupResult D law e d
  withColors : ∀ {I : Type w} (r : I → ℕ) {C : I → Type t}, (∀ i, r i ≤ k) →
    (∀ (P Q : Table (Fin n)) (f h : Colors.Tables (Fin n) r C),
      ColorResult r (coloredTables D law P Q r f h) (Stack.target P Q)
        (Equiv.refl _) f h (Mode.childLimit n) (D.bound n)) ∧
    (∀ (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode)
      (f h : Colors.Tables (Point (Fin n)) r C),
      ColorResult r (coloredSquares D law P Q a m r f h) (m.goal P Q)
        (Mode.tagged n) f h (Mode.finalLimit n) (D.bound n)) ∧
    (∀ {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃ Fin n) (d : H ≃ Fin n)
      (f : Cayley.Data G r C) (h : Cayley.Data H r C),
      ColoredGroupResult D law e d r f h)

theorem guarantees (D : Cut k) (law : Laws.{0} 40) (hn : 0 < n) :
    Guarantees.{u,v,w,t} D law n := by
  constructor
  · exact fun P Q => tables_correct D law P Q hn
  · exact squares_correct D law
  · intro G H _ _ e d
    exact groups D law e d hn
  intro I r C ar
  refine ⟨fun P Q => colored_tables D law P Q r hn ar,
    fun P Q a m => colored_squares D law P Q a m r ar,?_⟩
  intro G H _ _ e d f h
  exact colored_groups D law e d r f h hn ar

variable {A : Type} {o : Table (Fin n) → Table (Fin n) → Output A}
  {F : Table (Fin n) → Table (Fin n) → Goal (Perm A)} {l : ℕ} {b : ℝ}

theorem checked_grids (h : ∀ P Q, Correct (o P Q) (F P Q) l b) :
    Trace.Checked (fun P Q => (o P Q).reader) (fun P Q => (o P Q).data)
      (fun P Q => ¬ ∃ g, (F P Q).accepts g) b :=
  fun P Q => (h P Q).record.congr (h P Q).negative

end AllOrders

theorem Inputs.allOrders (h : Inputs.{0}) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    AllOrders.Guarantees.{u,v,w,t} (AllOrders.cutoff k) h.laws n :=
  AllOrders.guarantees _ _ hn

end QIso.Supplement
