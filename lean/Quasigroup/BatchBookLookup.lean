import Quasigroup.BatchBookTransfer
import Quasigroup.NameBoardResponse
import Quasigroup.FamilyRecords

/-! Resolve a requested pivot by a finite search in the original list. Equality of records can be implemented by a comparison in a singleton coset. -/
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

abbrev Item (G T : Type u) (n c : ℕ) (ε : ℝ) := G → List G → T → T → Shot G n c ε

def erase (p : Item G T n c ε) (r : G) (S : List G) (x y : T) := (p r S x y).state

variable (A : Relation G T) [DecidableEq A.Class]
    (U V : List T) (p : Item G T n c ε)

def lookup (U : List T) (x : A.Class) := U.find? (fun t => decide (A.tag 1 t = x))

theorem locate {x : A.Class} (m : x ∈ A.names U) :
    ∃ t, lookup A U x = some t ∧ A.tag 1 t = x := by
  have s : (lookup A U x).isSome = true := by
    obtain ⟨t,v,e⟩ := List.mem_map.mp m
    exact List.find?_isSome.mpr ⟨t,v,decide_eq_true e⟩
  have h : lookup A U x = some ((lookup A U x).get s) := (Option.some_get _).symm
  unfold lookup at h
  have v := List.find?_some h
  exact ⟨_,h,of_decide_eq_true v⟩

def query (r : G) (S : List G) (x y : A.Class) :=
  match lookup A U x, lookup A V y with
  | some t, some u => p r S t u
  | _, _ => NameBoard.zero G n c ε

theorem query_ok (h : A.Correct (erase p)) (r : G) (S : List G)
    (x : A.Class) (u : x ∈ A.names U) (y : A.Class) (v : y ∈ A.names V) :
    (reply (query A U V p r S x y).state).Correct (point r S x y).accepts := by
  obtain ⟨t,f,b⟩ := locate A U u
  obtain ⟨l,k,d⟩ := locate A V v
  rw [query,f,k,←b,←d]
  exact fun g => (and_congr Iff.rfl (A.original g t l)).trans (h r S t l g)
end QIso.BatchBook

