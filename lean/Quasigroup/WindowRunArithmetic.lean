import Quasigroup.WindowRunFinish

/-! Concrete input constructor. The translation operation is a sum of r scaled differences, followed by one application of the code map. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
variable [AddCommGroup G]

def arithmetic (p r : ℕ) (names : List Ω) (dictionary : List G)
    (view : G → G) (X : Ω → G) : Input Ω G p r where
  names := names
  zero := 0
  dictionary := dictionary
  view := view
  difference a b := view (X a-X b)
  translate a v c := view (a + ∑ i, (c i).val • (X (v i).1 - X (v i).2))

theorem models [Fintype Ω] [NeZero p] (W : Window G) (X : Ω → G)
    (hP : ∀ x : G, p • x = 0) {names : List Ω} {dictionary : List G}
    (names_all : ∀ x, x ∈ names) (len : names.length = Fintype.card Ω)
    (short : ∀ x ∈ dictionary, W.size x ≤ r)
    (hit : ∀ a, W.size a ≤ r → ∃ x ∈ dictionary, W.view x = W.view a) :
    Models (arithmetic p r names dictionary W.view X) W X hP :=
  ⟨names_all,len,rfl,rfl,short,hit,fun _ _ => rfl,fun _ _ _ => rfl⟩

end QIso.WindowRun

