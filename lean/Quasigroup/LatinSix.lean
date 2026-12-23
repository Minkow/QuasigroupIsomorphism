import Quasigroup.LatinTranspose
import Quasigroup.InputDecode

/-! A six-element example with different isotopy classes and a common main class. Its proof uses only the row invariant and an explicit role swap. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u}
  {P Q R : Table α} {n : ℕ}

open Input
namespace Six

def rows : Grid := #[
  #[0,1,2,3,4,5],
  #[1,0,3,2,5,4],
  #[2,3,4,5,0,1],
  #[3,4,5,0,1,2],
  #[4,5,0,1,2,3],
  #[5,2,1,4,3,0]]

set_option maxHeartbeats 600000 in
theorem valid : Input.Valid 6 rows := by decide

def source : Table (Fin 6) := make rows valid

def target := transpose source

theorem pair : Paired source 0 1 := by decide

set_option maxHeartbeats 600000 in
theorem no_pair : ∀ a b, Paired target a b → a = b := by decide

theorem different : ¬∃ r c s, source.Isotopy target r c s :=
  obstruction (by decide) pair no_pair

theorem same : Mode.mainClass.Rel source target (act (Equiv.swap 0 1) (fun _ => 1)) :=
  ⟨_,trivial,_,transposed source,rfl⟩

end Six

end QIso.Latin

