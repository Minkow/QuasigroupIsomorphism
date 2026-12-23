import Quasigroup.ShearPlanPowers

/-! Retain the actual coordinate schedule through the changes of subgroup indices in the filtration. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring Shifts Short Schreier FlagShear Board Adic
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d a M c : ℕ}
set_option maxHeartbeats 1100000
variable (F : Filtration A ρ h) [Finite G] (sq : Squarefree n)
    (multiple : ∀ i, (A i).p ∣ n)

variable (bound : n ≤ d) (few : n ≤ 2^c)

def step {N : Subgroup G} (s : ℕ) (r : Series n (F.level s) N t)
    (plan : Pack d c r) :
    Pack d c (.step (F.layer sq multiple s) r) := by
  refine ⟨(⟨digits bound,count sq few⟩,plan.val),?_⟩
  rw [Series.slots,plan.property]
  change (∑ _ : Primes n, (1 : ℕ)) + _ = _
  simp [Nat.succ_mul,add_comm]

def adjust {p q : ℕ} (e : p = q) (r : Series n (F.level q) (F.level 1) t)
    (plan : Pack d c r) : Pack d c
      ((congrArg (fun x => Series n (F.level x) (F.level 1) t) e).mpr r) := by
  subst p
  exact plan

def descending : ∀ k, Pack d c (F.down sq multiple k)
  | 0 => by
    rw [Filtration.down]
    exact ⟨(),by simp [Series.slots]⟩
  | k+1 => by
    rw [Filtration.down]
    exact adjust F (pow_succ' 2 k) _
      (step F sq multiple bound few (2^k) _ (descending k))

def chain (k : ℕ) (enough : h ≤ 2^k) :
    Pack d c (F.chain sq multiple k enough) :=
  changeFirst (F.vanishes enough) _ (descending F sq multiple bound few k)

end QIso.ShearPlan

