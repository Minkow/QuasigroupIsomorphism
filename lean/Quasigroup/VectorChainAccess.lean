import Quasigroup.VectorChainAnswer
import Quasigroup.IsolationCompress
import Quasigroup.FlagScanCheap

/-! Use the representative and generator lists from the original cut. Each target is shifted on the left. Compression before and after the union bounds both the intermediate and final lists. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan VectorModel Subgroup Isolation
universe u v
variable {G : Type u} [Group G] [Finite G] {J : Subgroup G}
    {L : List G × List G} {r b t : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y} {m : ℕ}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8192

def split (h : Complete J r L) : Tour J r where
  reps := L.1
  few := h.2.1
  cover := h.1
  keys := asKeys h.2.2.1
  all := all_keys h.2.2.1
  short := by
    rw [←List.length_map (f := J.subtype),as_keys]
    exact h.2.2.2

def atRep (A : Stage G) (J : Subgroup G) (g : G) : Stage J :=
  ⟨restrictBoard J A.board g,A.order⟩

omit [Finite G] [Finite Y] [DecidableEq Y] in
include base in
theorem cutBase (J : Subgroup G) : Sims.Base (⊤ : Subgroup J) U :=
  fun x _ h => Subtype.ext (base x.val (mem_top _) h)

variable (h : Complete J r L) (A : Stage G)
    (resolve : ∀ g : G, (atRep A J g).board.Answer)

def merge : A.board.Answer :=
  Isolation.answer A.board resolve (split h) (Sims.decides sz base)

theorem output (mass : Nat.card G ≤ 2^b) {x : G} {T : List G}
    (e : (merge sz base h A resolve).val = some (x,T)) : T.length ≤ b :=
  output_length A.board _ _ _ mass e

def packed := Isolation.pack A.board resolve (split h) (Sims.decides sz base)

omit [Finite G] in
theorem branches : (packed sz base h A resolve).length ≤ r :=
  Isolation.count A.board _ _ _

theorem intermediate (mass : Nat.card G ≤ 2^b) {x : G} {T : List G}
    (e : Records.join (packed sz base h A resolve) = some (x,T)) :
    T.length+1 ≤ r*(b+1) :=
  joined_length A.board _ _ _ mass e

end QIso.VectorChain

