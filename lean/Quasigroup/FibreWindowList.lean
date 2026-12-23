import Quasigroup.FibreWindowSearch
import Quasigroup.FibreWindowIndex

/-! The position list is the deduplicated short-word search crossed with the prime field. The bound on the number of positions is also a bound on the length of the concrete list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws Module
variable [Fintype I] [DecidableEq I] [∀ i, Finite (E i)] [Fintype J]
    (L : Rows (ZMod p) E strip) (d : ℕ) (R : Finset I)

def rootList (I : Type u) [Finite I] (d : ℕ) : Fintype (Index I d) := by
  letI := Fintype.ofFinite I
  exact Fintype.subtype (short I (8*d)) (short_spec I (8*d))

def items : Fintype (Window L R d) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  letI : Fintype (↥(listed L.boundary d R)) :=
    Fintype.subtype (search L.boundary d R) (search_iff L.boundary d R)
  exact Fintype.ofEquiv _ (Laws.split L R d).symm

def positions : List (Window L R d) :=
  letI := items L d R
  Finset.univ.toList

theorem includes (x : Window L R d) : x ∈ positions L d R := by
  letI := items L d R
  exact mem_toList.mpr (mem_univ x)

theorem length : (positions L d R).length = Nat.card (Window L R d) := by
  letI := items L d R
  rw [positions,length_toList,card_univ,Nat.card_eq_fintype_card]

end QIso.FibreWindow

