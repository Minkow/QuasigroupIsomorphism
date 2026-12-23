import Quasigroup.PhaseScanBases
import Quasigroup.PhaseScanOrder

/-! Enumerate actual row identifiers, each a base point paired with the vector of cyclic changes on the original generators. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

open FlagScan
variable {B : Deck X}

abbrev Key (X : Type v) (n : ℕ) := X × List (ZMod n)

def keys (n : ℕ) [NeZero n] (B : Deck X) (S : List G) : List (Key X n) :=
  (B.entries.filter fun x => decide (base B S x = x)).flatMap fun y =>
    (ordered n y S).map (Prod.mk y)

theorem key_mem {a : Key X n} :
    a ∈ keys n B S ↔ base B S a.1 = a.1 ∧ a.2 ∈ scan n a.1 S := by
  rw [keys,List.mem_flatMap]
  constructor
  · rintro ⟨y,m,h⟩
    obtain ⟨_,h1,rfl⟩ := List.mem_map.mp h
    exact ⟨of_decide_eq_true (List.mem_filter.mp m).2,ordered_mem.mp h1⟩
  rintro ⟨e,m⟩
  exact ⟨a.1,List.mem_filter.mpr ⟨B.all _,decide_eq_true e⟩,
    List.mem_map.mpr ⟨_,ordered_mem.mpr m,rfl⟩⟩

theorem unique_keys : (keys n B S).Nodup := by
  rw [keys,List.nodup_flatMap]
  refine ⟨fun _ _ => List.Nodup.map (fun _ _ e => congrArg Prod.snd e) once,?_⟩
  refine List.Pairwise.imp ?_ (List.nodup_iff_pairwise_ne.mp (B.once.filter _))
  intro x y ne a hx hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,e⟩ := List.mem_map.mp hy
  exact ne (congrArg Prod.fst e.symm)

abbrev Index (n : ℕ) [NeZero n] (B : Deck X) (S : List G) := {a // a ∈ keys n B S}

def positions (n : ℕ) [NeZero n] (B : Deck X) (S : List G) : Deck (Index n B S) where
  dec := inferInstance
  entries := (keys n B S).attach
  all := List.mem_attach _
  once := List.nodup_attach.mpr unique_keys

end QIso.PhaseScan

