import Quasigroup.SignedOrbitLaw

/-! The remaining subgroup must fix both signs of the two marked
coordinates. Commutation with every marker then follows in the group itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

def Anchored (K : Type u) [Field K] [DistribMulAction G (V I K)] (i j : I) (g : G) :=
  ∀ d x, (g • atom d i (x : K) = atom d i x) ∧ g • atom d j x = atom d j x

omit [Fintype I] in
theorem Anchored.swap (m : Anchored K i j g) : Anchored K j i g := fun _ _ =>
  ⟨(m _ _).2,(m _ _).1⟩

theorem Anchored.step_comm (a : Anchored K i j g) (iso : Isometry s I g) (d : Side) (x : K) :
    Commute (step s d i j x) (acts (V I K) g) := by
  apply AddMonoidHom.ext
  intro v
  change step s d i j x (g • v) = g • (step s d i j x v)
  rw [step_apply,step_apply,smul_add,smul_add,(a _ _).1,(a _ _).2,
    iso.reads (a (opp d) 1).2,iso.reads (a (opp (opp d)) 1).1]

namespace Component
variable (F : Component s I G)

theorem commute (m : r ∈ F.D) (v : acts (V I K) r = turn s d i j)
    (a : Anchored K i j g) : r*g = g*r := by
  have e : r = g*r*g⁻¹ := by
    apply F.same m (F.normal.conj_mem _ m _)
    rw [map_mul,map_mul,v]
    have c : Commute (turn s d i j) (acts (V I K) g) :=
      (a.step_comm (F.iso g) d 1).mul_left (a.swap.step_comm (F.iso g) d (-1))
    rw [←c.eq,mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]
  exact eq_mul_inv_iff_mul_eq.mp e

def unipotent (d : Side) (i j : I) (r : G) := orbitPart r (F.radicals d i j)

theorem cost [Finite K] (d : Side) (ij : i ≠ j) (r : G) :
    Nat.card (F.unipotent d i j r) ≤ Nat.card (V I K)^2 :=
  F.price d ij (orbitPart_le ..)

theorem contains (m : g ∈ F.D) (n : r ∈ F.D)
    (u : acts (V I K) g = push s d i (atom e k x)) (v : acts (V I K) r = turn s d i j)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : g ∈ F.unipotent d i j r :=
  orbitPart_mem ⟨root_lowers ik jk u,m⟩ (F.root_law m n u v ij ik jk)

def mark [Finite K] (p : ℕ) [Fact p.Prime] [Module (ZMod p) K] (n : r ∈ F.D)
    (v : acts (V I K) r = turn s d i j) (ij : i ≠ j)
    (rest : ∀ g ∈ H, Anchored K i j g) :
    Marker p H (F.unipotent d i j r) r :=
  orbitMarker (F.power p d i j) (F.stable (adapted_turn v ij))
    (fun g => F.commute n v (rest _ g.property))
    (fun g m => F.stable (stable_plane (F.iso g)
      (fun x => (rest _ m d x).1) (fun x => (rest _ m d x).2)))

end Component

end QIso.Signed
