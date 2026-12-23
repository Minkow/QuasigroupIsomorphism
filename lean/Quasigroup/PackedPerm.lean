import Quasigroup.SiftBuild
import Mathlib.Algebra.Group.TransferInstance

/-! Store both directions of each computed permutation in arrays.
Repeated point queries do not expand a word in the old generators. -/
set_option autoImplicit false
namespace QIso.Sims
variable {n : ℕ}

structure Packed (n : ℕ) where
  forward : Vector (Fin n) n
  backward : Vector (Fin n) n
  left : Function.LeftInverse backward.get forward.get
  right : Function.RightInverse backward.get forward.get

namespace Packed

def read (g : Packed n) : Equiv.Perm (Fin n) :=
  ⟨g.forward.get,g.backward.get,g.left,g.right⟩

@[simp] theorem tab_eq (f : Fin n → Fin n) : (Vector.ofFn f).get = f := by
  funext i
  exact Vector.getElem_ofFn i.isLt

def pack (g : Equiv.Perm (Fin n)) : Packed n :=
  ⟨Vector.ofFn g,Vector.ofFn g.symm,by rw [tab_eq,tab_eq]; exact g.left_inv,
    by rw [tab_eq,tab_eq]; exact g.right_inv⟩

@[simp] theorem read_pack (g : Equiv.Perm (Fin n)) : (pack g).read = g := by
  apply Equiv.ext
  intro i
  exact Vector.getElem_ofFn i.isLt

theorem pack_read (g : Packed n) : pack g.read = g := by
  cases g with
  | mk a b l r =>
    have h (v : Vector (Fin n) n) : Vector.ofFn v.get = v := by
      apply Vector.ext
      intro i m
      exact Vector.getElem_ofFn m
    simp only [pack,read,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,h]

def equiv (n : ℕ) : Packed n ≃ Equiv.Perm (Fin n) :=
  ⟨read,pack,pack_read,read_pack⟩

instance : Group (Packed n) := (equiv n).group
instance : Finite (Packed n) := Finite.of_injective _ (equiv n).injective

def toPerm (n : ℕ) : Packed n ≃* Equiv.Perm (Fin n) := (equiv n).mulEquiv

instance : MulAction (Packed n) (Fin n) where
  smul g i := g.read i
  one_smul i := by change toPerm n 1 i = i; rw [map_one]; rfl
  mul_smul g h i := by change toPerm n (g*h) i = _; rw [map_mul]; rfl

theorem base : Base (⊤ : Subgroup (Packed n)) (List.finRange n) := by
  intro g _ h
  apply (toPerm n).injective
  rw [map_one]
  apply Equiv.ext
  intro i
  exact h i (List.mem_finRange _)

theorem check (g : Packed n) (L : List (Packed n)) :
    member (List.finRange n) n g L = true ↔ g ∈ Short.groupOf L :=
  decides (by rw [Nat.card_fin]) base g L

end Packed
end QIso.Sims
