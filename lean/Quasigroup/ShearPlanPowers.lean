import Quasigroup.ShearPlanExtent

/-! In a squarefree layer exactly one digit is needed for each prime. The same coordinate family works at every depth. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring Shifts Short Schreier FlagShear Board Adic
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d a M c : ℕ}
set_option maxHeartbeats 1100000

theorem count (sq : Squarefree n) (le : n ≤ 2^c) : Fintype.card (Primes n) ≤ c := by
  have u : 2 ^ Fintype.card (Primes n) ≤ ∏ p : Primes n, p.val := by
    simpa using (Finset.prod_le_prod' (s := Finset.univ) (f := fun _ : Primes n => 2)
      (g := fun p => p.val) (fun p _ => (FlagShear.prime p).two_le))
  rw [FlagShear.product sq] at u
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (u.trans le)

def digits (le : n ≤ d) : PrimePowers (fun i : Primes n => i.val) d where
  p i := i.val
  e _ := 1
  prime i := ⟨FlagShear.prime i⟩
  eqn _ := (pow_one _).symm
  bound i :=
    let u := Nat.mem_primeFactors.mp i.property
    (Nat.le_of_dvd (Nat.pos_of_ne_zero u.2.2) u.2.1).trans le

variable {H N L : Subgroup G}

abbrev Pack (d c : ℕ) (s : Series n H N t) :=
  {r : Series.Schedule d c s // Series.slots s r = t * Fintype.card (Primes n)}

def changeFirst (e : H = L) (s : Series n H N t) (r : Pack d c s) :
    Pack d c (e ▸ s : Series n L N t) := by
  subst L
  exact r

end QIso.ShearPlan

