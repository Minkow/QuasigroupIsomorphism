import Quasigroup.LatinRotate

/-! Represent a change of roles and three independent relabelings on the common set of tagged symbols. The labels follow the source roles. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
variable {σ τ : Roles} {p q : Labels α} {a : Triple α}
  {g h : Perm (Point α)} (d : Miller.Order α)

def act (σ : Roles) (p : Labels α) : Perm (Point α) where
  toFun x := (σ x.1,p x.1 x.2)
  invFun y := (σ.symm y.1,(p (σ.symm y.1)).symm y.2)
  left_inv x := by simp
  right_inv y := by simp

def rename (σ : Roles) (p : Labels α) (a : Triple α) : Triple α :=
  move σ (fun i => p i (a i))

def Valid (P Q : Table α) (σ : Roles) (p : Labels α) :=
  ∀ x, Cell P x ↔ Cell Q (rename σ p x)

omit [Fintype α] [DecidableEq α]

theorem act_apply (σ : Roles) (p : Labels α) (i : Role) (x : α) :
    act σ p (i,x) = (σ i,p i x) := rfl

theorem rename_apply (σ : Roles) (p : Labels α) (a : Triple α) (i : Role) :
    rename σ p a (σ i) = p i (a i) := by simp [rename,move]

theorem act_mul (σ τ : Roles) (p q : Labels α) :
    act σ p * act τ q = act (σ*τ) (fun i => p (τ i)*q i) := Equiv.ext fun _ => rfl

theorem act_inv (σ : Roles) (p : Labels α) :
    (act σ p)⁻¹ = act σ⁻¹ (fun i => (p (σ⁻¹ i))⁻¹) := by ext x <;> rfl

theorem composed (σ τ : Roles) (p q : Labels α) (a : Triple α) :
    rename (σ*τ) (fun i => p (τ i)*q i) a = rename σ p (rename τ q a) := by
  funext i
  obtain ⟨i,rfl⟩ := (σ*τ).surjective i
  rw [rename_apply,Perm.mul_apply σ τ,rename_apply,rename_apply,Perm.mul_apply]

theorem undone (σ : Roles) (p : Labels α) (a : Triple α) :
    rename σ p (rename σ⁻¹ (fun i => (p (σ⁻¹ i))⁻¹) a) = a := by
  funext i
  obtain ⟨i,rfl⟩ := σ.surjective i
  rw [rename_apply]
  simp [rename,move]
  rfl

end QIso.Latin

