import Supplement.Colors.Issued
import Quasigroup.TallyCompact

/-!
# The colored search and its full coset

Only after comparing all positions separately in each successful
uncolored leaf do we join the surviving cosets. Every comparison
returns its cost, even when the filtered coset is empty.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors
open Equiv Short Schreier Glue Follow Agenda Geometry KnownBoard PrimeCuts
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} {X : Type} [Fintype X] [MulAction (Perm (Fin n)) X]
  {Z : Type v} (law : Laws.{0} c) (w : FibreScale.Ready n c ε) (P Q : Table (Fin n))
  (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def filterLeaf (a : Leaf (script law w P Q)) :=
  compare law w.toReady (Fintype.card_fin n).le f h cap a.out.1 a.out.2 (access law w P Q a)

def logEntry (a : Leaf (script law w P Q)) : State (Perm (Fin n)) × ℕ :=
  let t := filterLeaf law w P Q f h cap a
  (t.state,t.spent)

def ledger := (leaves law w P Q).map (logEntry law w P Q f h cap)

def states := (ledger law w P Q f h cap).map Prod.fst

def raw := Records.join (states law w P Q f h cap)

def answer := Sims.Cache.finish (Equiv.refl (Fin n)) (raw law w P Q f h cap)

theorem length : (ledger law w P Q f h cap).length ≤ (Rebuilt.search law w P Q).nodes := by
  rw [ledger,List.length_map]
  exact calls_le law w P Q

theorem raw_exact :
    (restrict (Stack.target P Q) f h).Matches (raw law w P Q f h cap) := by
  apply (Records.matches_iff _ _).mpr
  apply Records.union_correct
  intro g
  change P.Iso Q g ∧ Preserves f h g ↔ _
  rw [covers law w P Q g]
  constructor
  · rintro ⟨⟨a,m,t⟩,col⟩
    exact ⟨_,List.mem_map_of_mem (f := Prod.fst)
      (List.mem_map_of_mem (f := logEntry law w P Q f h cap) m),
      ((filterLeaf law w P Q f h cap a).correct g).mp ⟨t,col⟩⟩
  rintro ⟨s,m,t⟩
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,i,rfl⟩ := List.mem_map.mp k
  obtain ⟨p,b⟩ := ((filterLeaf law w P Q f h cap a).correct g).mpr t
  exact ⟨⟨a,i,p⟩,b⟩

theorem exact_answer :
    (restrict (Stack.target P Q) f h).Matches (answer law w P Q f h cap) :=
  compressed _ (raw_exact law w P Q f h cap)

theorem negative : answer law w P Q f h cap = none ↔
    ¬ ∃ g, P.Iso Q g ∧ Preserves f h g :=
  rejects (exact_answer law w P Q f h cap)

theorem short {r : Perm (Fin n)} {L : List (Perm (Fin n))}
    (e : answer law w P Q f h cap = some (r,L)) :
    (P.Iso Q r ∧ Preserves f h r) ∧ groupOf L = P.aut ⊓ stabilizer (Perm (Fin n)) f ∧
      L.length ≤ Latin.Mode.childLimit n := by
  haveI : Nonempty (Fin n) := ⟨Follow.root w.core.ready⟩
  have ok := exact_answer law w P Q f h cap
  rw [e] at ok
  have bound := (Fintype.card_fin n).le.trans Nat.lt_log2_self.le
  have b : 2^L.length ≤ Nat.card (groupOf L) := compression_size (Equiv.refl _) e
  have sub : groupOf L ≤ P.aut := ok.2.le.trans inf_le_left
  exact ⟨ok.1,ok.2,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (b.trans (P.size_of_subgroup bound (groupOf L) (fun _ m => sub m)))⟩

theorem compact_state {s : State (Perm (Fin n))} (m : s ∈ states law w P Q f h cap) :
    Compact n s := by
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp k
  exact (filterLeaf law w P Q f h cap a).compact

end QIso.Supplement.Colors
