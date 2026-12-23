import Quasigroup.DigitTraceLog

/-! Transport the charge list across sequential primary comparisons. Each component consumes the old surviving subgroup, including the empty case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DigitTrace
open CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n c : ℕ} {b : Prices}
set_option maxHeartbeats 1400000

variable {K : Type w} (q : K → G → Prop) (e : K → ℕ)
    (apply : ∀ k, ∀ {H : G → Prop} {l : ℕ}, Result H l →
      Result (fun g => H g ∧ q k g) (l+e k))
    (cost : ∀ k, ∀ {H : G → Prop} {l : ℕ} (x : Result H l),
      Log x.calls b → Log (apply k x).calls b)

def each {A : G → Prop} {n : ℕ} (d : Result A n) (r : Log d.calls b) :
    ∀ L : List K, Log (Calls.each q e apply d L).calls b
  | [] => r
  | k::L => each (apply k d) (cost k d r) L

def collect (z : Result (fun _ : G => True) 0) (L : List K) (full : ∀ k, k ∈ L) :
    Log (Calls.combine q e apply z L full).calls b :=
  each q e (@apply) (@cost) z ((Log.empty b).cast (Nat.eq_zero_of_le_zero z.upper).symm) L

end QIso.DigitTrace

