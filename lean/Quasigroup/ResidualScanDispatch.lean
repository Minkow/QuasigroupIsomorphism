import Quasigroup.ResidualScanNontrivial

/-! The branch on solubility only looks at the position action. The exceptional procedure can assume a nontrivial product quotient and a non-soluble position image. -/
noncomputable section
set_option autoImplicit false
namespace QIso.ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
universe u v
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    (D : I → Input G) (f : J →* G)
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

open Isolation QuotientScan
variable {c d z L B M : ℕ} [Finite G] [Fintype I]
set_option maxHeartbeats 1480000

variable {Z : QuotientScan.Result G} (w : Separated D Z d z L)
    {X : Type u} [Finite X] (τ : Z.J →* Equiv.Perm X)
    {p b : ℕ}

variable {member : Z.J → List Z.J → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (cap : Nat.card Z.J ≤ 2^b)

def probe (member : Z.J → List Z.J → Bool) (b : ℕ) (O : Deck X) : Bool :=
  detects τ O (list member (internal Z.lists.2) b)

omit [Finite X] in
include ok cap in
theorem probe_ok (O : Deck X) :
    probe τ member b O = true ↔ IsSolvable τ.range :=
  scanned ok τ O cap (internal_all _)

variable [Fact p.Prime] (O : Deck X) (degree : Nat.card X ≤ M)
    (other : ¬IsSolvable τ.range → Adic.Prepared τ p b)

def dispatch : Adic.Prepared τ p b :=
  if h : probe τ member b O = true then
    Mixed.prepared ok τ degree ((probe_ok τ ok cap O).mp h) p b
  else other (mt (probe_ok τ ok cap O).mpr h)

theorem easy (e : IsSolvable τ.range) :
    (dispatch τ ok cap O degree other).tests = ∅ := by
  rw [dispatch,dif_pos ((probe_ok τ ok cap O).mpr e)]
  rfl

theorem hard (e : ¬IsSolvable τ.range) :
    dispatch τ ok cap O degree other = other e := by
  rw [dispatch,dif_neg (mt (probe_ok τ ok cap O).mp e)]

end QIso.ResidualScan

