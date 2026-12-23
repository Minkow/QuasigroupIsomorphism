import Supplement.AllOrders.Colors
import Supplement.Cayley.Conclusion

/-!
# Cayley tables at every positive order
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AllOrders
open Equiv Short Schreier Glue KnownBoard Latin
universe u v w t
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n k : ℕ} (D : Cut k) (law : Laws.{0} 40)
  {G : Type u} {H : Type v} [Group G] [Group H]
  (e : G ≃ Fin n) (d : H ≃ Fin n)

def GroupResult : Prop :=
  let o := tables D law (Cayley.table e) (Cayley.table d)
  Cayley.Result e d o.state (fun _ => True) ⊤ o.reader o.data o.count (D.bound n)

theorem groups (hn : 0 < n) : GroupResult D law e d := by
  let P := Cayley.table e
  let Q := Cayley.table d
  let o := tables D law P Q
  have t := tables_correct D law P Q hn
  have s : Cayley.Safe e d o.state := fun _ _ j =>
    ⟨(t.coset_output j).1,(t.coset_output j).2.1.le⟩
  refine ⟨s,Cayley.uncolored e d _ s _ (fun _ _ i => (t.coset_output i).2.1)
    t.negative t.short,?_,?_,t.paid⟩
  · intro a
    exact iff_of_true ((t.check (Equiv.refl _) _).mpr (Cayley.encode_iso e d a)) trivial
  exact t.record.congr (t.negative.trans (not_congr
    ((Cayley.exists_iff e d).trans exists_true_iff_nonempty.symm)))

variable {I : Type w} (r : I → ℕ) {C : I → Type t}
  (f : Cayley.Data G r C) (h : Cayley.Data H r C)

def ColoredGroupResult : Prop :=
  let o := coloredTables D law (Cayley.table e) (Cayley.table d)
    r (Cayley.relabel e r f) (Cayley.relabel d r h)
  Cayley.Result e d o.state (Cayley.Agree r f h) (Cayley.fixing r f)
    o.reader o.data o.count (D.bound n)

theorem colored_groups (hn : 0 < n) (ar : ∀ i, r i ≤ k) :
    ColoredGroupResult D law e d r f h := by
  have t := colored_tables D law (Cayley.table e) (Cayley.table d)
    r hn ar (Cayley.relabel e r f) (Cayley.relabel d r h)
  refine ⟨Cayley.color_safe e d r f h t.solution,Cayley.transported e d r f h t.solution,?_,
    t.record.congr (not_congr (Cayley.exists_colored_iff e d r f h)),t.paid⟩
  intro a
  apply (t.solution.2.2 (Cayley.encode e d a)).trans
  exact ⟨fun u => (Cayley.agree_iff e d r f h a).mp u.2,
    fun u => ⟨Cayley.encode_iso e d a,(Cayley.agree_iff e d r f h a).mpr u⟩⟩

end QIso.Supplement.AllOrders
