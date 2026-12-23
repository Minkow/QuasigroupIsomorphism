import Quasigroup.CentralOrbits

/-!
# Permuted direct decompositions

The elementary abelian space is written multiplicatively. Its
subgroups are precisely its subspaces over the prime field. A direct
decomposition is given by an actual coordinate isomorphism.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Equiv Overlap
universe u
variable {E : Type u} [Group E] {H : Subgroup (MulAut E)}

def Stable (H : Subgroup (MulAut E)) (A : Subgroup E) :=
  ∀ g : H, ∀ a ∈ A, g.val a ∈ A

def Irreducible (H : Subgroup (MulAut E)) :=
  ∀ A : Subgroup E, Stable H A → A = ⊥ ∨ A = ⊤

structure DirectBlocks (H : Subgroup (MulAut E)) where
  I : Type u
  [indices : Fintype I]
  [many : Nontrivial I]
  V : I → Type u
  [groups : ∀ i, Group (V i)]
  [finite : ∀ i, Finite (V i)]
  [positive : ∀ i, Nontrivial (V i)]
  rep : E ≃* (∀ i, V i)
  perm : H →* Perm I
  tracks : ∀ (g : H) (i : I) (x y : E), rep x i = rep y i →
    rep (g.val x) (perm g i) = rep (g.val y) (perm g i)

attribute [instance] DirectBlocks.indices DirectBlocks.many DirectBlocks.groups
  DirectBlocks.finite DirectBlocks.positive

namespace DirectBlocks
variable (D : DirectBlocks H)
abbrev atBlock (i : D.I) := Axes.fixed D.perm i

def coord (i : D.I) := (Pi.evalMonoidHom D.V i).comp D.rep.toMonoidHom

def unit (i : D.I) (t : D.V i) : E := D.rep.symm (Pi.mulSingle i t)

@[simp] theorem read_unit (i : D.I) (t : D.V i) : D.rep (D.unit i t) i = t := by simp [unit]

theorem off_unit (i j : D.I) (t : D.V i) (ne : j ≠ i) : D.rep (D.unit i t) j = 1 := by
  rw [unit,D.rep.apply_symm_apply,Pi.mulSingle_eq_of_ne ne]

theorem onto (i : D.I) : Function.Surjective (D.coord i) := fun y => ⟨_,D.read_unit i y⟩

theorem fix (i : D.I) (g : D.atBlock i) : D.perm g.val i = i := g.property

def read (i : D.I) (g : D.atBlock i) (t : D.V i) := D.rep (g.val.val (D.unit i t)) i

theorem read_val (i : D.I) (g : D.atBlock i) (x : E) :
    D.read i g (D.rep x i) = D.rep (g.val.val x) i := by
  have h := D.tracks g.val i _ x (D.read_unit i _)
  rw [D.fix i g] at h
  exact h

theorem read_mul (i : D.I) (g h : D.atBlock i) (t : D.V i) :
    D.read i (g*h) t = D.read i g (D.read i h t) :=
  (D.read_val i g (h.val.val (D.unit i t))).symm

theorem read_one (i : D.I) (t : D.V i) : D.read i 1 t = t := D.read_unit i t

def action (i : D.I) : D.atBlock i →* MulAut (D.V i) where
  toFun g := {
    toFun := D.read i g
    invFun := D.read i g⁻¹
    left_inv x := by rw [← D.read_mul,inv_mul_cancel,D.read_one]
    right_inv x := by rw [← D.read_mul,mul_inv_cancel,D.read_one]
    map_mul' x y := by
      obtain ⟨a,rfl⟩ := D.onto i x
      obtain ⟨b,rfl⟩ := D.onto i y
      change D.read i g (D.rep a i * D.rep b i) =
        D.read i g (D.rep a i) * D.read i g (D.rep b i)
      rw [← Pi.mul_apply,← map_mul,D.read_val,D.read_val,D.read_val,map_mul,map_mul,Pi.mul_apply]
  }
  map_one' := MulEquiv.ext (D.read_one i)
  map_mul' g h := MulEquiv.ext (D.read_mul i g h)

theorem action_val (i : D.I) (g : D.atBlock i) (x : E) :
    D.action i g (D.rep x i) = D.rep (g.val.val x) i := D.read_val i g x

theorem core_le (i : D.I) : D.perm.ker ≤ D.atBlock i := fun g hg =>
  (Axes.fixed_iff _ _ _).mpr (by rw [MonoidHom.mem_ker.mp hg]; rfl)

def part (i : D.I) : D.perm.ker →* MulAut (D.V i) :=
  (D.action i).comp (inclusion (D.core_le i))

theorem detect (g : D.perm.ker) (h : ∀ i ∈ Finset.univ, D.part i g = 1) : g = 1 := by
  apply Subtype.ext
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  apply D.rep.injective
  funext i
  have e := D.action_val i (inclusion (D.core_le i) g) x
  change D.part i g (D.rep x i) = D.rep (g.val.val x) i at e
  rw [h i (Finset.mem_univ _),MulAut.one_apply] at e
  exact e.symm

end DirectBlocks
end QIso.Factors
