import Quasigroup.SeparationRoute
import Quasigroup.LocalClass

/-! Use the order of the original group even for the kernels
upstairs. No order of a covering group enters the numerical bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Cover
variable {ι : Type u} {C W : ι → Type u} [∀ i, Group (C i)] [∀ i, Group (W i)]
    (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i)

variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]

abbrev radical (i : ι) := inside π z (stage π z) i

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem inject (b : ℕ) (i : ι) :
    Function.Injective (fun x : inside π z b i => back π z x.val) := by
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext e ?_
  exact (show up π z x.val = 1 from x.property.2).trans
    (show up π z y.val = 1 from y.property.2).symm

omit [Fintype ι] [∀ i, Finite (W i)] in
theorem order_le (i : ι) : Nat.card (radical π z i) ≤ Nat.card G :=
  Nat.card_le_card_of_injective _ (inject π z _ i)

structure Blocks (A : Finset ℕ) (p r : ι → ℕ) (w b : ℕ) : Prop where
  full : Function.Surjective π
  covers : ∀ i, Function.Surjective (z i)
  perfect : ∀ i, Perfect (⊤ : Subgroup (W i))
  tiny : ∀ i, Nat.card (z i).ker ≤ 2
  two : 2 ∈ A
  primes : ∀ i, p i ∈ A ∧ Nat.Prime (p i) ∧ IsPGroup (p i) (radical π z i)
  order : Nat.card G ≤ 2^w
  enough : ∀ i, 0 < r i ∧ w*10 ≤ (r i)^2*b
  layers : ∀ i, ∃ g : Fin (r i) → square π z,
    Weighted.Geometry (radical π z i) (p i) (r i) g

namespace Blocks
variable {π z} {A : Finset ℕ} {p r : ι → ℕ} {w b : ℕ} (d : Blocks π z A p r w b)
include d

theorem classes (i : ι) : ClassLE (radical π z i) (Corners.classCap b) := by
  obtain ⟨_,prime,pg⟩ := d.primes i
  haveI : Fact (p i).Prime := ⟨prime⟩
  obtain ⟨_,t⟩ := d.layers i
  exact t.estimate prime.one_lt (d.enough i).1 pg ((order_le π z i).trans d.order) (d.enough i).2

theorem localInputs : Local π z A (fun _ => Corners.classCap b) :=
  ⟨d.full,d.covers,d.perfect,d.tiny,d.two,fun i => ⟨p i,d.primes i⟩,d.classes⟩

theorem end_bound [IsSolvable π.ker] {k : ℕ} (room : Nat.card G < 2^(k+1)) :
    Endpoint π k (Local.lengthCap (Fintype.card ι * Corners.classCap b)) A := by
  have h := d.localInputs.endpoint room (t := (Fintype.card ι * Corners.classCap b).log2+1)
  apply h
  simpa using Nat.lt_log2_self (n := Fintype.card ι * Corners.classCap b)

end Blocks

end Cover
end QIso.Separation
