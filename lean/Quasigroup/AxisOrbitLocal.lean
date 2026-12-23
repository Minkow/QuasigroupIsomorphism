import Quasigroup.AxisOrbitImage

/-! At each central step only representations of the projected stabilizer of order at most the orbit size are needed. The parent is allowed to be much larger. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisOrbit
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {H L R N : Subgroup G}
    {p q r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 14500
set_option synthInstance.maxHeartbeats 165000

open AxisRank Cross

def Light (N H : Subgroup G) (t : Fin 3 → H) (p d r : ℕ) : Prop :=
  ∀ {A : Type u} [AddCommGroup A] [Finite A] {e : ℕ},
    Nat.card A = p^e → Nat.card A ≤ 2^d → ∀ ρ : Rep H A, N.subgroupOf H ≤ ρ.ker →
      ∀ i, moved (act ρ (t i)) ^ r ≤ Nat.card A^2

variable (H : Subgroup G) [L.Normal] [R.Normal]
    (s : Layer N L R) [Finite G] [Fact p.Prime] [Fact q.Prime]
    (prime : IsPGroup p N) (cop : q.Coprime p) (t : Fin 3 → H) (tame : Common t q)
    {d : ℕ} (degree : H.relIndex N ≤ 2^d) (h : Light N H t p d r)

include prime cop tame degree h s in
theorem Layer.rate : keeps (mid H L R) (Layer.axis H t) L r := by
  obtain ⟨e,a⟩ := prime_order prime s.low
  have dv : Nat.card (s.space H) ∣ p^e := by
    rw [s.card H,←a]
    exact relIndex_dvd_card _ _
  obtain ⟨m,_,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp dv
  have b := h e ((s.small H).trans degree) (s.action H) (s.quiet H)
  unfold keeps
  rw [←s.card H]
  exact AxisRank.three _ (s.kernel_bound H prime cop t tame) b

include prime cop tame degree h in
omit [L.Normal] [R.Normal] in
theorem local_rate {b : ℕ} (many : 0 < r) (fit : 6*d ≤ b*r) [N.Normal] :
    H.relIndex N ≤ 2^b * H.relIndex (N ⊓ Layer.axis H t) := by
  haveI := prime.isNilpotent
  refine price (chain (fun i => ?_)) degree many fit
  let a : Layer N (level N (i+1)) (level N (i+2)) :=
    ⟨decrease N (by omega),decrease N (show 1 ≤ i+1 by omega),
      by rw [commutator_comm]; exact extra N (i+1)⟩
  exact a.rate H prime cop t tame degree h

end QIso.AxisOrbit

