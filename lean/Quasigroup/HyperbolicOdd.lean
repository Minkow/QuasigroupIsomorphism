import Quasigroup.HyperbolicSixPoints

/-! The elementary shear is a product of three disjoint transpositions on the norm-one level set. Hence it is outside the derived group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
namespace Small
local notation "B" => ZMod 2
local notation "ε" => quadraticShape (ZMod 2)
local notation "e₀" => pos (ZMod 2) (0:Fin 2)
local notation "e₁" => pos (ZMod 2) (1:Fin 2)

theorem binary_root : Flat ε e₀ e₁ :=
  ⟨null_high _ _,null_high _ _,high_high _ _ _⟩

def oddRoot : full ε (Fin 2) := ⟨binary_root.aut,binary_root.safe⟩

def three : Equiv.Perm (level B) :=
  Equiv.swap u₁ v₁ * Equiv.swap u₂ v₂ * Equiv.swap u₃ v₃

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem triples : on_level B oddRoot = three := by
  apply Equiv.ext
  intro z
  apply Subtype.ext
  change move ε e₀ e₁ z.val = (three z).val
  rcases alternatives z with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem odd : parity B oddRoot = -1 := by
  rw [parity,MonoidHom.comp_apply,triples,three,map_mul,map_mul,Equiv.Perm.sign_swap (by decide),
    Equiv.Perm.sign_swap (by decide),Equiv.Perm.sign_swap (by decide)]
  decide

theorem binary_failure :
    ¬ elementaryGroup ε (Fin 2) ≤ OmegaPlus B (Fin 2) := by
  intro h
  have n := even oddRoot (h binary_root.basic)
  rw [odd] at n
  exact (by decide : (-1:ℤˣ) ≠ 1) n

end Small

end QIso.Hyperbolic

