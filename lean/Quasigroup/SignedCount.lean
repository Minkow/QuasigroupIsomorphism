import Quasigroup.SignedDetermine

/-! The order estimate charges two arbitrary vectors. It makes no
reference to the number of generators in the parameter space. -/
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

theorem priced [Finite K] (iso : ∀ g : G, Isometry s I g) (inj : Distinguishes D (V I K))
    (ij : i ≠ j) (low : D ≤ lowering G (plane K d i j) (wall K d i j)) :
    Nat.card D ≤ Nat.card (V I K)^2 := by
  let code := fun g : D => (g.val • atom (opp d) i (1:K),g.val • atom (opp d) j (1:K))
  have unique : Function.Injective code := by
    intro g h e
    apply Subtype.ext
    apply inv_mul_eq_one.mp
    have m : g.val⁻¹ * h.val ∈ D := D.mul_mem (D.inv_mem g.property) h.property
    apply inj _ m
    apply (iso _).determines ij (low m)
    · rw [mul_smul,inv_smul_eq_iff]
      exact (congrArg Prod.fst e).symm
    rw [mul_smul,inv_smul_eq_iff]
    exact (congrArg Prod.snd e).symm
  simpa only [Nat.card_prod,pow_two] using Nat.card_le_card_of_injective _ unique

structure Component (s : Shape K) (I : Type v) [Fintype I] (G : Type w)
    [Group G] [DistribMulAction G (V I K)] where
  D : Subgroup G
  normal : D.Normal
  inj : Distinguishes D (V I K)
  iso : ∀ g : G, Isometry s I g

namespace Component
variable (F : Component s I G)

def radicals (d : Side) (i j : I) : Subgroup G :=
  lowering G (plane K d i j) (wall K d i j) ⊓ F.D

omit [DecidableEq I] in
theorem inj_sub (m : H ≤ F.D) : Distinguishes H (V I K) :=
  fun g hg => F.inj g (m hg)

theorem price [Finite K] (d : Side) (ij : i ≠ j) (m : H ≤ F.radicals d i j) :
    Nat.card H ≤ Nat.card (V I K)^2 :=
  priced F.iso (F.inj_sub (m.trans inf_le_right)) ij (m.trans inf_le_left)

theorem power (p : ℕ) [Fact p.Prime] [Module (ZMod p) K] (d : Side) (i j : I) :
    IsPGroup p (F.radicals d i j) :=
  low_power p (show F.radicals d i j ≤ lowering G (plane K d i j) (wall K d i j) from
    inf_le_left) (F.inj_sub inf_le_right)

end Component

end QIso.Signed
