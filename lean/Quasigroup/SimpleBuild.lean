import Quasigroup.LayerSize
import Quasigroup.Nonabelian
import Quasigroup.OffsetRows
import Mathlib.Data.Finite.Sigma

/-! Flatten a product of direct products to its actual simple
positions. A slot may have zero positions, namely a trivial group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

structure SimpleBuild (K : I → Type v) [∀ i, Group (K i)] where
  inside : I → Type v
  [names : ∀ i, Fintype (inside i)]
  T : ∀ i, inside i → Type v
  [group : ∀ i j, Group (T i j)]
  [simple : ∀ i j, IsSimpleGroup (T i j)]
  [finite : ∀ i j, Finite (T i j)]
  nonab : ∀ i j, Nonabelian (T i j)
  split : ∀ i, K i ≃* (∀ j, T i j)

attribute [instance] SimpleBuild.names SimpleBuild.group SimpleBuild.simple SimpleBuild.finite

namespace SimpleBuild

def of_leaf [∀ i, Finite (K i)] (h : entire K) (hp : prime K = 0) : SimpleBuild K where
  inside i := Coordinate (socle (K i))
  T _ j := j.Factor
  nonab _ j := j.nonab
  split := simple_product h hp

variable (D : SimpleBuild K)
abbrev Index := Σ i, D.inside i
abbrev Factor (x : D.Index) := D.T x.fst x.snd

def unpack (x : D.Index) : K x.fst →* D.Factor x :=
  (Pi.evalMonoidHom (D.T x.fst) x.snd).comp (D.split x.fst).toMonoidHom

theorem unpack_onto (x : D.Index) : Function.Surjective (D.unpack x) := by
  intro y
  refine ⟨(D.split x.fst).symm (Pi.mulSingle x.snd y),?_⟩
  change D.split x.fst ((D.split x.fst).symm _) x.snd = y
  rw [MulEquiv.apply_symm_apply,Pi.mulSingle_eq_same]

def pack : (∀ i, K i) ≃* (∀ x : D.Index, D.Factor x) where
  toFun y x := D.unpack x (y x.fst)
  invFun z i := (D.split i).symm (fun j => z ⟨i,j⟩)
  left_inv y := funext fun i => (D.split i).symm_apply_apply (y i)
  right_inv z := by
    funext x
    exact congrFun ((D.split x.fst).apply_symm_apply (fun j => z ⟨x.fst,j⟩)) x.snd
  map_mul' x y := funext fun i => map_mul (D.unpack i) _ _

def positions (i : I) : Finset D.Index := Finset.univ.image (Sigma.mk i)

theorem exists_at (x : D.Index) : x ∈ D.positions x.fst :=
  Finset.mem_image.mpr ⟨x.snd,Finset.mem_univ _,rfl⟩

theorem unpack_eq (i : I) (x y : ∀ i, K i) :
    (∀ j ∈ D.positions i, D.pack x j = D.pack y j) ↔ x i = y i := by
  constructor
  · intro h
    exact (D.split i).injective (funext fun j => h ⟨i,j⟩ (D.exists_at _))
  intro h j hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
  exact congrArg (D.unpack ⟨i,k⟩) h

theorem bits (i : I) :
    ∑ j ∈ D.positions i, Real.logb 2 (Nat.card (D.Factor j)) = Real.logb 2 (Nat.card (K i)) := by
  rw [Nat.card_congr (D.split i).toEquiv,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'),positions,Finset.sum_image]
  exact (show Function.Injective (@Sigma.mk _ D.inside i) from
    fun _ _ e => eq_of_heq (Sigma.mk.inj e).2).injOn

end SimpleBuild
end QIso.Glue.Active
