import Quasigroup.ShearBillSeries
import Quasigroup.ShearPlanRoute

/-! Transfer the trace with the route through the equality of the flag kernel and the first shear subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500

open ShearPlan FlagShear Carry Wiring Adic
variable {H N : Subgroup G} {e t : ℕ} (b : Board G)

def rename {s r : State G} (e : m = n) (x : Trace s r m l) : Trace s r n l :=
  ⟨x.used,x.log,x.upper.trans_eq e,x.reject,fun h => (x.full h).trans e⟩

def moveReplay (e₀ : H = N) (r : Board.Route b N e t) (data : r.need)
    (read : ∀ s : r.last.Answer, Trace s.val (r.restore data s).val m l) :
    ∀ s : (move b e₀ r).last.Answer,
      Trace s.val ((move b e₀ r).restore (moveData b e₀ r data) s).val m l := by
  subst H
  exact read

variable {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
    {h d a M c : ℕ} (F : Filtration A ρ h) [Finite G] (sq : Squarefree n)
    (multiple : ∀ i, (A i).p ∣ n)
    [Fintype I] (B₀ : Board G)
    {J : Type z} {B : J → Axis.{w}} {π : G →* Changes B}
    (onto : Function.Surjective π) (eq : π.ker = F.level 1)
    (pol : Policy G a d M) (small : Nat.card G ≤ 2^a)
    (bound : n ≤ d) (few : n ≤ 2^c)
    (span : extent n B₀ ^ (8^(Nat.clog 2 h)) ≤ M)
    (guide : PricedPolicy pol l)

def route :
    let q := stage F sq multiple B₀ onto eq
    let data := ShearPlan.reverse F sq multiple B₀ onto eq pol small bound few span
    ∀ s : q.route.last.Answer, Trace s.val (q.route.restore data s).val
      (Nat.clog 2 h * Fintype.card (Primes n)) l := by
  let r := chain F sq multiple bound few (Nat.clog 2 h) (Nat.le_pow_clog (by decide) _)
  refine moveReplay B₀ eq (F.route sq multiple B₀)
    (ShearPlan.supply pol F.check_ok small _ r.val B₀ B₀.first span) ?_
  intro s
  exact rename r.property (series pol F.check_ok small guide _ r.val B₀ B₀.first span s)

end QIso.ShearBill

