import Quasigroup.NormalGateCharge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! A coarse uniform exponent for the inspection polynomial. No evaluation of a group order or an index is required to run the program. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

variable {u v d m s r t : ℕ}
set_option maxHeartbeats 4900000

def polynomial (t : ℕ) :=
  let b := (t+1)*t
  let p := perKey t t b
  perPrelude t t t t t + (t+t)*(t+t)*p + perVisit b t p t

theorem polynomial_le (big : 2 ≤ t) : polynomial t ≤ t^32 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le big
  unfold polynomial perPrelude perVisit perProbe perRound perKey Sims.perBuild Sims.perSift
  ring_nf
  omega

theorem uniform (big : 2 ≤ t) (fst : u ≤ t) (snd : v ≤ t)
    (first : d ≤ t) (second : m ≤ t) (keys : s ≤ t) (index : r ≤ t) :
    allowance u v d m s r ≤ t^32 := by
  have caps : Sims.fuel m v ≤ (t+1)*t :=
    Nat.mul_le_mul (Nat.succ_le_succ ((Nat.log2_le_self m).trans second)) snd
  refine le_trans ?_ (polynomial_le big)
  unfold allowance polynomial perPrelude perVisit perProbe perRound perKey
    Sims.perBuild Sims.perSift
  dsimp only
  gcongr

end QIso.NormalGate

