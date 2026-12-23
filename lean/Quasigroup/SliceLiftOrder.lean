import Quasigroup.SmallScreen

/-! A uniform exponent for the three plane tests. This uses the order-three matrix at two, and order dividing two at odd primes. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)]
    {π : G →* ∀ i, W i} {P : ι → Subgroup G} (c : Slices π P)
    {s : Finset ι} {p q : ℕ} (pg : ∀ i ∈ s, IsPGroup p (P i ⊓ π.ker : Subgroup G))
set_option maxHeartbeats 760000

open Cross Planes Planes.PlanarSL
variable {K : Type v} [Field K] {D : Type w} [Fintype D] [DecidableEq D]
    {a j k : D}

def period (p : ℕ) := if p = 2 then 3 else 2

theorem prime_to [Fact p.Prime] : p.Coprime (period p) := by
  unfold period
  split
  · subst p; decide
  · exact (Nat.coprime_primes Fact.out (by decide : Nat.Prime 2)).mpr ‹_›

theorem turns : (turn K p)^(period p) = 1 := by
  by_cases e : p = 2
  · rw [period,turn,if_pos e,if_pos e,pow_succ,pow_two,thrice]
  · rw [period,turn,if_neg e,if_neg e,pow_two,twice]

theorem power (i : Fin 3) : (letters K p a i)^(period p) = 1 := by
  let E := MonoidHom.mulSingle (fun _ : Fin 3 => SL K D) i
  change (E (single a (turn K p)))^period p = 1
  rw [←map_pow,←map_pow,turns,map_one,map_one]

theorem commute (i j : Fin 3) : Commute (letters K p a i) (letters K p a j) := by
  by_cases e : i = j
  · subst i; exact Commute.refl _
  exact Pi.mulSingle_commute (f := fun _ => SL K D) e _ _

end QIso.SliceLift

