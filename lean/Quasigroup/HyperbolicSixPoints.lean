import Quasigroup.HyperbolicSign

/-! The six norm-one vectors of the split binary four-space. Each row is paired with its image under one elementary orthogonal shear. -/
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

def bits (a b c d : B) : F B := (![a,b],![c,d])

theorem frame_bits (z : F B) : bits (z.1 0) (z.1 1) (z.2 0) (z.2 1) = z := by
  have h (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  ext i <;> rcases h i with rfl | rfl <;> rfl

theorem plane_value (a b c d : B) : singular (bits a b c d) = a*c+b*d := by
  rw [singular,dotProduct,Fin.sum_univ_two]
  rfl

def u₁ : level B := ⟨bits 1 0 1 0,by rw [plane_value]; decide⟩
def v₁ : level B := ⟨bits 1 1 1 0,by rw [plane_value]; decide⟩
def u₂ : level B := ⟨bits 0 1 0 1,by rw [plane_value]; decide⟩
def v₂ : level B := ⟨bits 1 1 0 1,by rw [plane_value]; decide⟩
def u₃ : level B := ⟨bits 1 0 1 1,by rw [plane_value]; decide⟩
def v₃ : level B := ⟨bits 0 1 1 1,by rw [plane_value]; decide⟩

set_option maxRecDepth 4096 in
theorem alternatives (x : level B) :
    x = u₁ ∨ x = v₁ ∨ x = u₂ ∨ x = v₂ ∨ x = u₃ ∨ x = v₃ := by
  have all : ∀ a b c d : B, a*c+b*d = 1 →
      bits a b c d = u₁.val ∨ bits a b c d = v₁.val ∨
      bits a b c d = u₂.val ∨ bits a b c d = v₂.val ∨
      bits a b c d = u₃.val ∨ bits a b c d = v₃.val := by decide
  have t := all (x.val.1 0) (x.val.1 1) (x.val.2 0) (x.val.2 1)
  rw [←plane_value,frame_bits] at t
  simpa only [Subtype.val_inj] using t x.property

end Small

end QIso.Hyperbolic

