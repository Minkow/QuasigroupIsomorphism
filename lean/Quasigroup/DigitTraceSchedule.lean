import Quasigroup.DigitTracePrimary
import Quasigroup.CallCostPolicy
import Quasigroup.PrimePass

/-! The full-search fallback at an out-of-range prime is never invoked on a digit. Positivity of a scheduled exponent selects the supplied policy. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DigitTrace
open Shifts CallCost
open Short Schreier Glue Adic
universe u
variable {G : Type u} [Group G] [Finite G] {H N : Subgroup G}
    {I A : Type u} [Finite I] [AddCommGroup A] [Finite A]
    {K : Type} [Fintype K] {m : K → ℕ} [∀ k, NeZero (m k)] {Z : Type}
    {P : Action G I A (ZMod (∏ k, m k))} {c b : Pattern I (ZMod (∏ k, m k)) Z}
    {cop : Pairwise fun i j => (m i).Coprime (m j)}
    {a d M e : ℕ} {member : G → List G → Bool}
    (pol : Policy G a d M) (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

variable {u : G} {S : List G} (h : P.CoarseAnswer (CRT.read m cop) b c u S)
    (size : Nat.card A ≤ 2^a) (small : Nat.card I ≤ M) (r : PrimePowers m d)


variable {l : Prices} (guide : PricedPolicy pol l)
set_option maxHeartbeats 2310000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 12500

def scheduled :
    Log (Action.CoarseAnswer.scheduled pol ok h size small r).calls l := by
  letI := r.prime
  have reduced : Nat.card b.Open ≤ M :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans small
  let plan := fun k => prepare pol ok S reduced (h.piece k).perm (r.p k)
  have pos (k : K) (nz : 0 < r.e k) : r.p k ≤ d :=
    le_of_not_gt fun t => nz.ne' (r.zero k t)
  let read : ∀ k, 0 < r.e k → Priced (plan k) l := by
    intro k nz
    unfold plan Adic.prepare
    rw [dif_pos (pos k nz)]
    exact guide S reduced (h.piece k).perm (r.p k) (pos k nz)
  exact all (B := fun k => ZMod (m k)) (φ := CRT.read m cop) h size (PrimePowers.f (m := m)) PrimePowers.onto r.kill plan read
    Finset.univ.toList (fun _ => by simp) ok

end QIso.DigitTrace

