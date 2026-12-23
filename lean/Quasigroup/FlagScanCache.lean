import Quasigroup.FlagScanDeck

/-! Tabulate a dependent function once on an ordered list. Updating the fallback function at its own values preserves its extension exactly, including on an empty domain. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


namespace Deck
universe v
variable {I : Type u} {Y : I → Type v} (A : Deck I) (f : ∀ i, Y i)

/-- Keep the table as data. Returning a function directly lets the
compiler pass the query index into the builder and repeat the fold. -/
structure Table (Y : I → Type v) where
  rows : List (Σ i, Y i)
  get : ∀ i, Y i

def put [DecidableEq I] (r : Σ i, Y i) (g : ∀ i, Y i) : ∀ i, Y i :=
  Function.update g r.fst r.snd

@[noinline] def cache : Table Y :=
  letI := A.dec
  let T := A.entries.map (fun i => (⟨i,f i⟩ : Σ j, Y j))
  ⟨T,T.foldr put f⟩

theorem rows_length : (A.cache f).rows.length = A.entries.length := by simp [cache]

theorem cache_eq : (A.cache f).get = f := by
  letI := A.dec
  change (A.entries.map (fun i => (⟨i,f i⟩ : Σ j, Y j))).foldr put f = f
  generalize A.entries = L
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.map_cons,List.foldr_cons,ih]
    exact Function.update_eq_self i f

end Deck
end QIso.FlagScan
