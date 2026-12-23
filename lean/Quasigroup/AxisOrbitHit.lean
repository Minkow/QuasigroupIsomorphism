import Quasigroup.AxisOrbitBase

/-! Lift a projected placement to one common conjugate in H. The conjugating element lies in the projection kernel, so none of the projected coordinates change. -/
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

open MulAction
variable {W : Type v} [Group W] (π : G →* W) (H : Subgroup G)

variable [Finite G] [Fact p.Prime] [Fact q.Prime] {s : Fin 3 → G}
    (prime : IsPGroup p π.ker) (cop : q.Coprime p) (tame : Common s q)
    (pos : ∀ i, π (s i) ∈ H.map π)

def good (N H : Subgroup G) (t : Fin 3 → G) := {x : N | ∀ i, x.val * t i * x.val⁻¹ ∈ H}

include prime cop tame pos in
theorem hit : (good π.ker H s).Nonempty := by
  obtain ⟨d,u⟩ := IsPGroup.iff_card.mp prime
  have a : ¬q ∣ Nat.card (part π H) := by
    rw [size]
    exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp
      ((cop.pow_right d).of_dvd_right ((relIndex_dvd_card _ _).trans (dvd_of_eq u)))
  obtain ⟨v,m,b⟩ := tame.fixed a (fun i => stays π H (pos i))
  obtain ⟨x,rfl⟩ := mem_orbit_iff.mp m
  refine ⟨x⁻¹,fun i => ?_⟩
  have e : (↑(s i*(x.val*1)) : G ⧸ H) = ↑(x.val*1) := b i
  rw [mul_one,eq_comm,QuotientGroup.eq,←mul_assoc] at e
  change x.val⁻¹ * s i * x.val⁻¹⁻¹ ∈ _
  rwa [inv_inv]

variable (a : good π.ker H s)

def atPoint (j : Fin 3) : H := ⟨a.val.val * s j * a.val.val⁻¹,a.property j⟩

omit [Finite G] [Fact p.Prime] [Fact q.Prime] in
theorem retained (j : Fin 3) : π (atPoint π H a j).val = π (s j) := by
  change π (a.val.val*s j*a.val.val⁻¹) = _
  rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp a.val.property,one_mul,inv_one,mul_one]

include tame in
omit [Finite G] [Fact p.Prime] [Fact q.Prime] in
theorem same : Common (atPoint π H a) q := by
  refine ⟨fun i j => Subtype.ext ((tame.comm i j).map (MulAut.conj a.val.val)).eq,fun i => ?_⟩
  exact Subtype.ext (show (MulAut.conj a.val.val (s i))^q = 1 by rw [←map_pow,tame.exp,map_one])

end QIso.AxisOrbit

