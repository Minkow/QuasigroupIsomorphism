import Quasigroup.VectorModelTerminal
import Quasigroup.OrbitGenerators

/-! Enumerate the cosets using only group operations and the given membership test. Equality of positions tests one difference. The enumeration is unique and complete. -/
set_option autoImplicit false
namespace QIso.IndexBoard
open Short Schreier Shifts FlagScan VectorModel
universe u
variable {G : Type u} [Group G] {S T : List G} {N : Subgroup G} {m : ℕ}
    {member : G → List G → Bool} (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U)
    (gen : groupOf S = ⊤) (list : groupOf T = N) (small : Small ⊤ N m)
set_option maxHeartbeats 750000

def test (member : G → List G → Bool) (T : List G) (g : G) := member g T

include ok list in
theorem legal (g : G) : test member T g = true ↔ g ∈ N := (ok g T).trans (by rw [list])

def eqTest : DecidableEq (G ⧸ N) :=
  letI : DecidablePred (· ∈ N) := fun g =>
    decidable_of_iff (test member T g = true) (legal ok list g)
  inferInstance

def enumerate : Deck (G ⧸ N) where
  dec := eqTest ok list
  entries := (tour (test member T) S m).map QuotientGroup.mk
  all x := by
    have h : Small (groupOf S) N m := by rw [gen]; exact small
    obtain ⟨a,b⟩ := closed (legal ok list) h
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨t,e,w⟩ := factor (legal ok list) a b (show g ∈ groupOf S by rw [gen]; exact Subgroup.mem_top _)
    exact List.mem_map.mpr ⟨t,e,QuotientGroup.eq.mpr (raw_le (legal ok list) b w)⟩
  once := by
    have h : Small (groupOf S) N m := by rw [gen]; exact small
    have s := (closed (legal ok list) h).1.unique
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact s.imp (fun {_ _} u e => u (QuotientGroup.eq.mp e.symm))

theorem length : (enumerate ok gen list small).entries.length ≤ m := by
  have h : Small (groupOf S) N m := by rw [gen]; exact small
  have s := (closed (legal ok list) h).1
  rw [enumerate,List.length_map]
  exact h _ s.inside s.unique

end QIso.IndexBoard

