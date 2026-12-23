import Quasigroup.BatchSeedClose

/-! Scan candidates from the end of a list. Cache the current closure, recomputing it only when a generator is inserted. -/
set_option autoImplicit false
namespace QIso.BatchSeed
open Glue Grow Finset
universe u v w t
variable {α : Type u} [Fintype α] [DecidableEq α] (P : Table α)
  {k : ℕ}

structure Batch (α : Type u) where
  roots : List α
  span : Finset α
  fills : ℕ

def enter (S : Finset α) (x : α) (b : Batch α) : Batch α :=
  if x ∈ b.span then b
  else ⟨x::b.roots,close P (S ∪ insert x b.roots.toFinset),b.fills+1⟩

def scan (S : Finset α) : List α → Batch α
  | [] => ⟨[],close P S,1⟩
  | x::X => enter P S x (scan S X)

structure Valid (S : Finset α) (X : List α) (b : Batch α) : Prop where
  inside : ∀ x ∈ b.roots, x ∈ X
  distinct : b.roots.Nodup
  outside : ∀ x ∈ b.roots, x ∉ S
  cache : b.span = P.generated (S ∪ b.roots.toFinset)
  covered : ∀ x ∈ X, x ∈ b.span
  paid : 2^b.roots.length * S.card ≤ b.span.card
  count : b.fills = b.roots.length + 1

theorem empty (S : Finset α) : Valid P S [] (scan P S []) := by
  constructor <;> simp [scan,closed]
  exact Finset.card_le_card fun x hx => (P.in_generated _ _).mpr (P.seed _ hx)

namespace Valid
variable {P} {S : Finset α} {X : List α} {b : Batch α}
    (h : Valid P S X b) {x : α}

include h in
theorem contains : S ∪ b.roots.toFinset ⊆ b.span := by
  rw [h.cache]
  exact fun _ p => (P.in_generated _ _).mpr (P.seed _ p)

include h in
theorem skip (m : x ∈ b.span) : Valid P S (x::X) b :=
  ⟨fun y p => List.mem_cons_of_mem _ (h.inside y p),h.distinct,h.outside,h.cache,
    fun y p => (List.mem_cons.mp p).elim (fun t => t.symm ▸ m) (h.covered y),h.paid,h.count⟩
end Valid
end QIso.BatchSeed

