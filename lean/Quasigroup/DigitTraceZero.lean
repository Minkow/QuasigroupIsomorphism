import Quasigroup.DigitTraceLayers

/-! If the exponent is zero, the filtration has no digit. No screen, positive result or guide is required to carry the earlier log unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DigitTrace
open CallCost Gluing Gluing.Calls Tensor Adic
universe u
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    {R : Type} {Y : Type u} [AddCommGroup R] [AddCommGroup Y] [DistribMulAction G Y] [Finite Y]
    {n a p e : ℕ} {b : Prices} {σ : G →* Equiv.Perm I}
    (S : letI := perm σ R; Section G (I → R) Y)
    (f : ℤ →+ R) (onto : Function.Surjective f)
    (kill : ∀ x : R, p^e • x = 0)
    (q : Adic.Prepared σ p a) (cost : Priced q b)
    (pass : ∀ s ∈ q.tests, wordAct Y s [0,1,2] = 0)
    (P : Patch G Y) (y : Y) {A : G → Prop} (x : Result A n) (r : Log x.calls b)
set_option maxHeartbeats 2320000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 12500

def withZero (avail : 0 < e → Priced q b) :
    Log (Adic.digits σ S f onto kill q.solve pass P y x).calls b := by
  cases e with
  | zero => exact r
  | succ e => exact powered S f onto kill q (avail (Nat.succ_pos e)) pass P y x r

end QIso.DigitTrace

