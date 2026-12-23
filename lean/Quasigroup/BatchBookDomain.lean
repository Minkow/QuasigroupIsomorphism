import Quasigroup.BatchBookColors
import Quasigroup.BatchBookLookup

/-! Refine the local oracle specification to the classical record search theorem. Only original records are submitted to the tuple search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBook
open Equiv Short Schreier Glue Records
universe u v w t
variable {G : Type u} [Group G] {X Y T : Type u}
open KnownBoard Clifford PrimeCuts NameBoard
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
variable (A : Relation G T) [DecidableEq A.Class] (U V : List T)
    (p : Item G T n (BatchFee.step c) ε) (h : A.Correct (erase p))
    (a : BatchWalk.Access G n c ε) (w : NameBoard.Ready n c ε)
    (r : G) (S : List G)

def policy : Tests G A.Class n (BatchFee.step c) ε :=
  ⟨query A U V p,colors a w⟩

def domain (n : ℕ) (ε : ℝ) := 2^((2+NameBoard.cut n ε)*costLog n)

include h in
theorem local_spec (k L : ℕ) :
    ∃ t : Procedures G A.Class, Exact t (domain n ε) ∧
      Records.solve (policy A U V p a w).erase (A.names U) (A.names V) L r S k =
        Records.solve t (A.names U) (A.names V) L r S k := by
  let F := fun (S : List G) (D : List A.Class) f g => (colors a w S D f g).state
  have e := A.translated (erase p) h (domain n ε) F
    (fun s d u b t v => colors_ok a w s d t v u (b.trans BatchFee.size))
  exact transfer _ _ (policy A U V p a w).erase (A.onClasses (erase p) F) r S k L _ rfl e (query_ok A U V p h)

def book : Ledger G n (BatchFee.step c) ε :=
  (policy A U V p a w).solve (A.names U) (A.names V)
    (2^(NameBoard.cut n ε*costLog n)) r S (6*costLog n/NameBoard.cut n ε)
end QIso.BatchBook

