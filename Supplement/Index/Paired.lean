import Supplement.Index.Labels
import Supplement.Index.Return

/-!
# Degree bound for paired coordinates

A shear from one coordinate to another can also change the partner
of the pivot. No condition on this second change is imposed beyond
normalization of the subgroup. The count omits the pivot column.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]
universe i j k l
variable {K : Type k} {I : Type i} {W : Type j} {Y : Type l} [Field K]
variable (R : Bool → I → K → G)
namespace Root

def Paired : Prop :=
  ∀ (b c : Bool) (i j : I), i ≠ j → ∀ a : K, ∃ g : G, Normalizes R g ∧
    (∀ t, g * R c j t * g⁻¹ = R c j t * R b i (a*t)) ∧
    ∀ d k, (d ≠ c ∨ k ≠ j) → (d ≠ !b ∨ k ≠ i) → ∀ t, g * R d k t * g⁻¹ = R d k t

variable {R}

theorem Paired.columns (h : Paired R) :
    Columns (label R false (X := X) (Z := Z)) := by
  intro w i j n a
  obtain ⟨g,v,f,p⟩ := h false false i j n a
  obtain ⟨u,t⟩ := move v w
  exact ⟨u,fun s => t.product (f s),fun k e => funext (fun s =>
    t.single (p _ _ (Or.inr e) (Or.inl (by decide)) s))⟩

theorem Paired.cross (h : Paired R) (b : Bool) :
    Cross (label R b (X := X) (Z := Z)) (label R (!b)) := by
  intro w i j n a
  obtain ⟨g,v,f,p⟩ := h b (!b) i j n a
  obtain ⟨u,t⟩ := move v w
  have d : b ≠ !b := by simp
  refine ⟨u,?_,fun s => t.product (f s),fun k y z => funext (fun s =>
    t.single (p _ _ (Or.inr z) (Or.inr y) s))⟩
  exact funext fun k => funext fun s => t.single (p _ _ (Or.inl d) (Or.inl d) s)

attribute [local instance] finiteHom
theorem degree [Finite K] [Finite G] [Finite X] [Nontrivial I] [Finite I]
    (l : Laws R) (z : Central R) (p : Paired R) (m : Moves R X) :
    ((Nat.card K ^ (Nat.card I-1) - 1) * Nat.card K + 1) * Nat.card K ^ (Nat.card I-1) ≤ Nat.card X := by
  obtain ⟨Z,_,_,c,b,s⟩ := supported R z m
  have a : Active (label R false (X := X) (Z := Z)) := by
    cases b with
    | false => exact s
    | true => exact (p.cross true).active s
  exact (double_bound p.columns (p.cross false) (additive R l false) a).trans
    (space_bound R X c)

end Root
end QIso.Supplement.Index
