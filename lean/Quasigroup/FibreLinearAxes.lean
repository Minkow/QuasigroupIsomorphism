import Quasigroup.FlagScanBasis
import Quasigroup.VectorChart
import Quasigroup.EliminationBlocks
import Quasigroup.BatchSliceGrid

/-! Build the two coordinate systems block by block. A quotient is listed by deduplicating the projected local tuples. No enumeration of a product of all rows is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLinear
open Module Gluing FlagScan Elimination Finset
universe u v w
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 14000
variable {p : ℕ} [Fact p.Prime] {I : Type u} {J : Type v}
    {E : I → Type w} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {strip : J → Finset I}

def deck (X : Type*) [Finite X] : Deck X :=
  Deck.ofList (BatchSlice.list X) BatchSlice.present

variable [Fintype I] (L : ∀ i, Deck (E i))

def width := ∑ i, (L i).vectors.length

def axes (p : ℕ) [Fact p.Prime] [∀ i, Module (ZMod p) (E i)] :
    Space E ≃ₗ[ZMod p] (Fin (width L) → ZMod p) :=
  ((Pi.basis fun i => (L i).basis p).reindex
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp [width]))).equivFun

theorem width_bound [∀ i, Finite (E i)] :
    width L ≤ ∑ i, Nat.card (E i) := by
  refine sum_le_sum fun i _ => ?_
  letI := Fintype.ofFinite (E i)
  rw [Nat.card_eq_fintype_card,← (L i).size]
  exact List.length_filter_le _ _

variable [∀ i, Finite (E i)] (B : Rows (ZMod p) E strip)

def outputs (j : J) : Deck (B.D j) :=
  (deck (Slice E (strip j))).above (B.legal j)

end QIso.FibreLinear

