import Quasigroup.PrimaryDecompose

/-! Restriction to prime kernels gives a faithful and surjective homomorphism onto the unrestricted product of their automorphism groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable (sq : Squarefree n) (kill : ∀ x : X, n • x = 0)

abbrev Factors (n : ℕ) (X : Type u) [AddCommGroup X] := (i : Key n) → AddAut (V i X)

def split (n : ℕ) : AddAut X →* Factors n X where
  toFun a i := aut i a
  map_one' := funext fun i => map_one (aut i)
  map_mul' a b := funext fun i => map_mul (aut i) a b

include sq kill

theorem ext {f g : X →+ Y} (e : ∀ i : Key n, ∀ x : V i X, f x.val = g x.val) : f = g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := spans sq kill x
  change f (∑ i, (z i).val) = g (∑ i, (z i).val)
  rw [map_sum,map_sum]
  exact sum_congr rfl fun i _ => e i (z i)

theorem faithful : Function.Injective (split n (X := X)) := by
  intro a b h
  apply AddEquiv.ext
  intro x
  have e : a.toAddMonoidHom = b.toAddMonoidHom := ext sq kill fun i z =>
    congrArg Subtype.val (DFunLike.congr_fun (congrFun h i) z)
  exact DFunLike.congr_fun e x

def merge (a : Factors n X) : AddAut X :=
  ((join sq kill).symm.trans (AddEquiv.piCongrRight a)).trans (join sq kill)

theorem merged (a : Factors n X) : split n (merge sq kill a) = a := by
  funext i
  apply AddEquiv.ext
  intro x
  apply Subtype.ext
  let s := join sq kill
  have r : s.symm x.val = Pi.single i x := s.symm_apply_eq.mpr (single i x).symm
  change s (AddEquiv.piCongrRight a (s.symm x.val)) = (a i x).val
  rw [r,← single i (a i x)]
  apply congrArg s
  funext j
  change a j ((Pi.single i x : (k : Key n) → V k X) j) = _
  by_cases ne : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same]
  rw [Pi.single_eq_of_ne ne,Pi.single_eq_of_ne ne,map_zero]

theorem full (a : Factors n X) : a ∈ (split n).range :=
  ⟨merge sq kill a,merged sq kill a⟩

end QIso.Primary

