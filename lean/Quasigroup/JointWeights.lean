import Quasigroup.KernelSum
import Quasigroup.CrossTransfer

/-! Joint weights with values in a free central subgroup. The same
separation argument as for common kernels works over additive groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {B Z : Subgroup G} (ab : ∀ x y : Z, x*y = y*x)
    (center : ∀ b : B, ∀ z : Z, Commute b.val z.val)
    (free : FreeOn ρ Z)

def weight (ρ : Rep G M) (c : B → Z) : AddSubgroup (End M) where
  carrier := {f | ∀ b : B, act (adj ρ) b.val f = act ρ (c b).val * f}
  zero_mem' _ := by rw [map_zero,mul_zero]
  add_mem' {x y} a d b := by rw [map_add,a b,d b,mul_add]
  neg_mem' {x} a b := by rw [map_neg,a b,mul_neg]

include center ab in
theorem scale_weight (z : Z) {c : B → Z} {f : End M} (m : f ∈ weight ρ c) :
    act ρ z.val * f ∈ weight ρ c := by
  intro b
  have e : Commute (act ρ z.val) (act ρ (c b).val) :=
    (show Commute z.val (c b).val from congrArg Subtype.val (ab z (c b))).map _
  calc
    _ = act ρ z.val * act (adj ρ) b.val f := by
      rw [conjugate,conjugate,←mul_assoc _ (act ρ z.val),
        ((center b z).map (act ρ)).eq,mul_assoc,mul_assoc,mul_assoc]
    _ = _ := by rw [m b,←mul_assoc,e.eq,mul_assoc]

def left (ρ : Rep G M) (z : G) : End (End M) :=
  AddMonoidHom.mk' (fun f => act ρ z * f) (mul_add _)

def probe (ρ : Rep G M) (b z : G) : End (End M) :=
  act (adj ρ) b - left ρ z

theorem read_probe {c : B → Z} {f : End M} (m : f ∈ weight ρ c) (b : B) (z : Z) :
    probe ρ b.val z.val f = (act ρ (c b).val - act ρ z.val)*f := by
  change act (adj ρ) b.val f - act ρ z.val * f = _
  rw [m b,sub_mul]

include center ab free in
theorem distinguish (χ : I → B → Z) (inj : Function.Injective χ) :
    Separates (fun i => weight ρ (χ i)) := by
  intro i j ne
  obtain ⟨b,d⟩ := Function.ne_iff.mp (inj.ne ne)
  refine ⟨probe ρ b.val (χ j b).val,?_,?_,?_⟩
  · intro k f m
    rw [read_probe m b (χ j b),sub_mul]
    exact (weight ρ (χ k)).sub_mem (scale_weight ab center _ m) (scale_weight ab center _ m)
  · intro f m
    rw [read_probe m b (χ j b),sub_self,zero_mul]
  intro f m eq
  rw [read_probe m b (χ j b)] at eq
  apply AddMonoidHom.ext
  intro x
  apply free.inject d
  change ((act ρ (χ i b).val - act ρ (χ j b).val) * f) x = (act ρ (χ i b).val - act ρ (χ j b).val) 0
  rw [eq,map_zero]
  rfl

include center ab free in
theorem weight_count [Finite M] [Finite I] {p a : ℕ} (size : Small M p a)
    (χ : I → B → Z) (inj : Function.Injective χ) (pos : ∀ i, weight ρ (χ i) ≠ ⊥) :
    Nat.card I ≤ a*a := by
  letI := Fintype.ofFinite I
  letI := finite_end M
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (((distinguish ab center free χ inj).size pos).trans size.end_size.size)

end QIso.Soluble.Linear
