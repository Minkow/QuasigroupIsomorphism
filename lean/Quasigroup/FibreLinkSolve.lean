import Quasigroup.FibreLinkEquality
import Quasigroup.FibreLinkPivot

/-! Reduce matrix coverage to single-entry comparisons and coloring on bounded invariant lists. The entry test used for finding anchors precedes the record recursion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
namespace Matrix
variable [Finite G] [Finite I] [Finite J] {R : Matrix G I J}
    (T : Query G I J) (h : R.Sound T) {l : Limits}
    (cap : l.Bounds G I J) (colors : Palette G l.slots)
    (r : G) (S : List G)
def walk (a : R.Anchors) [DecidableEq a.relation.Class] :
    Answer (fun g => g ∈ coset r (groupOf S) ∧ R.covers g) l := by
  let A := a.relation
  let U := left I J
  let V := right I J
  let F := colors.ask A.Class
  let p : Procedures G A.Class := ⟨a.entry T,F⟩
  let run := Records.solve p (A.names U) (A.names V) l.width r S l.height
  have spec : (reply run.answer).Correct (fun g => g ∈ coset r (groupOf S) ∧ R.covers g) ∧
      run.nodes + run.comparisons ≤ l.calls ∧ run.leaves ≤ l.leaves := by
    have e := A.translated (a.compare T) (a.valid T h) l.slots F (colors.ok A.Class)
    obtain ⟨t,ok,eq⟩ := BatchBook.transfer (A.names U) (A.names V) p
      (A.onClasses (a.compare T) F) r S l.height l.width _ rfl e (a.entry_ok T h)
    have order := (Nat.card_le_card_of_injective _ (groupOf S).subtype_injective).trans
      cap.order
    have f := Records.reduction t (A.names U) (A.names V) r S (k := l.cut) l.pos le_rfl
      l.large order (by rw [Relation.names,List.length_map]
                        exact (lengths (I := I) (J := J)).1.trans_le cap.left)
      (by rw [Relation.names,List.length_map]
          exact (lengths (I := I) (J := J)).2.trans_le cap.right) ok
    rw [show run = _ from eq]
    exact ⟨fun g => (and_congr_right (fun _ => ((A.family_iff U V g).trans
      (family a g)).symm)).trans (f.1 g),f.2.1,f.2.2⟩
  exact ⟨run,spec.1,spec.2.1,spec.2.2⟩

def solve (member : G → List G → Bool)
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L) (support : R.Supported S) :
    Answer (fun g => g ∈ coset 1 (groupOf S) ∧ R.covers g) l := by
  let U := store T S
  let f := read U
  have v : ∀ i j, (reply (f i j)).Correct
      (fun g => g ∈ coset 1 (groupOf S) ∧ R.edge i j g) := by
    intro i j
    rw [show f i j = _ from stored T S i j]
    exact h 1 S i j
  by_cases b : ready f = true
  · let a := extract f v b
    letI := a.equality member ok U (complete T S h support)
    exact Matrix.walk T h cap colors 1 S a
  refine ⟨Records.rejected _,Reply.rejected.mpr ?_,Nat.zero_le _,Nat.zero_le _⟩
  exact fun ⟨g,p,e⟩ => b (necessary f v p e)

end Matrix
end QIso.FibreLink

