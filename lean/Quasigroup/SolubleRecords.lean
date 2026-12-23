import Quasigroup.SolubleColors
import Quasigroup.RecordPoint
import Quasigroup.FamilyRecords

/-! Use the soluble algorithm at every small-orbit leaf of the
record search. The ambient action on the formal classes can have
a nonsoluble kernel. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
open Glue Factors
variable {member : G → List G → Bool}

def procedures (member : G → List G → Bool) (b : ℕ) (X : Type v)
    [MulAction G X] [DecidableEq X] : Records.Procedures G X :=
  ⟨Records.comparePoint b,colorTransport member⟩

variable (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)
include ok

theorem exact [DecidableEq X] (b m : ℕ)
    (cap : ∀ (S : List G) (x : X), Small (groupOf S) (stabilizes x) b) :
    Records.Exact (procedures member b X) m :=
  ⟨fun r S x y => Records.compare_correct b r S x y (cap S x),
    fun _ _ inv _ c d => colors_correct ok inv c d⟩

variable {R : Type v} (A : Records.Relation G R)
  (solveOne : G → List G → R → R → State G)
  (one : A.Correct solveOne) (U V : List R)

theorem families [Finite G] (r : G) (S : List G)
    {a b k d z : ℕ} (hz : 0 < z) (bound : 100*(a+1)*(b+1)*z ≤ k)
    (large : 2*(b+1)*z ≤ d) (count : Nat.card (groupOf S) ≤ 2^(a*d*d))
    (left : U.length ≤ 2^(b*d)) (right : V.length ≤ 2^(b*d)) :
    letI := A.decideEq solveOne one
    let T := A.onClasses solveOne (colorTransport member)
    let F := Records.solve T (A.names U) (A.names V) (2^(k*d)) r S (a*d/k)
    (reply F.answer).Correct (fun g => g ∈ coset r (groupOf S) ∧ A.family U V g) ∧
    F.nodes + F.comparisons ≤ 2^(d*d/z) ∧ F.leaves ≤ 2^(d*d/(100*z)) := by
  letI := A.decideEq solveOne one
  exact A.transport solveOne U V r S hz bound large count left right one
    (colorTransport member)
    (fun _ _ inv _ c d => colors_correct ok inv c d)

end QIso.Soluble
