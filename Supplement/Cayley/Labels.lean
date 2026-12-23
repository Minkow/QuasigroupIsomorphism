import Quasigroup.Basic
import Quasigroup.InsideList
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Cayley tables with independent labelings

Both carriers may have their own group structure and numbering. A
permutation of the table labels yields a multiplicative equivalence
exactly when the multiplication test holds.
-/
set_option autoImplicit false
namespace QIso.Supplement.Cayley
open Equiv Short
universe u v
variable {G : Type u} {H : Type v} [Group G] [Group H] {n : ℕ}
  (e : G ≃ Fin n) (d : H ≃ Fin n)

def table : Table (Fin n) where
  mul x y := e (e.symm x * e.symm y)
  left x := e.bijective.comp ((Equiv.mulLeft (e.symm x)).bijective.comp e.symm.bijective)
  right y := e.bijective.comp ((Equiv.mulRight (e.symm y)).bijective.comp e.symm.bijective)

def encode (a : G ≃* H) : Perm (Fin n) := (e.symm.trans a.toEquiv).trans d

theorem encode_iso (a : G ≃* H) : (table e).Iso (table d) (encode e d a) := by
  intro x y
  simp [table,encode]

def decode (g : Perm (Fin n)) (h : (table e).Iso (table d) g) : G ≃* H where
  toEquiv := (e.trans g).trans d.symm
  map_mul' x y := by
    have i := h (e x) (e y)
    apply d.injective
    simpa [table] using i

@[simp] theorem decode_encode (a : G ≃* H) : decode e d _ (encode_iso e d a) = a := by
  ext x
  simp [decode,encode]

@[simp] theorem encode_decode (g : Perm (Fin n)) (h : (table e).Iso (table d) g) :
    encode e d (decode e d g h) = g := by
  ext x
  simp [decode,encode]

theorem exists_iff :
    (∃ g, (table e).Iso (table d) g) ↔ Nonempty (G ≃* H) :=
  ⟨fun ⟨g,h⟩ => ⟨decode e d g h⟩, fun ⟨a⟩ => ⟨_,encode_iso e d a⟩⟩

def labelHom : MulAut G →* Perm (Fin n) where
  toFun := encode e e
  map_one' := by ext x; simp [encode]
  map_mul' a b := by ext x; simp [encode]

theorem labelHom_injective : Function.Injective (labelHom e) := by
  intro a b t
  apply MulEquiv.ext
  intro x
  apply e.injective
  simpa [labelHom,encode] using DFunLike.congr_fun t (e x)

theorem labelHom_range : (labelHom e).range = (table e).aut := by
  ext g
  change (∃ a, encode e e a = g) ↔ (table e).Iso (table e) g
  exact ⟨fun ⟨a,t⟩ => t ▸ encode_iso e e a,fun t => ⟨_,encode_decode e e g t⟩⟩

end QIso.Supplement.Cayley
