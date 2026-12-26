import Supplement.Primitive.Stabilizer

/-!
# A bound for characters vanishing on a subgroup

The target is a finite group in which every nonidentity element
generates. Evaluating at one more element gives at most as many
new choices as the index lost on adjoining this element.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]

def PrimeLine (Z : Type v) [Group Z] : Prop :=
  ∀ a : Z, a ≠ 1 → Function.Surjective (fun i : ℤ => a^i)

abbrev Characters (Z : Type v) [CommGroup Z] (P : Subgroup G) :=
  {χ : G →* Z // P ≤ χ.ker}

variable [Finite G] [Finite Z]

local instance finiteHom : Finite (G →* Z) :=
  Finite.of_injective (fun f : G →* Z => (f : G → Z)) DFunLike.coe_injective

omit [Finite Z] in
theorem relative {P : Subgroup G} (c : PrimeLine Z)
    (f : Characters Z P) (g : G) (n : f.val g ≠ 1) :
    Nat.card Z ≤ P.relIndex (P ⊔ zpowers g) := by
  let A := P ⊔ zpowers g
  let d := f.val.comp A.subtype
  have v : Function.Surjective d := by
    intro z
    obtain ⟨i,h⟩ := c _ n z
    refine ⟨(⟨g,(show zpowers g ≤ A from le_sup_right) (mem_zpowers g)⟩ : A)^i,?_⟩
    rw [map_zpow]
    exact h
  have l : P.subgroupOf A ≤ d.ker := fun _ m => f.property m
  have t := Primitive.antitone_index l
  rwa [index_ker,MonoidHom.range_eq_top.mpr v,card_top] at t

theorem extend {P : Subgroup G} (c : PrimeLine Z)
    (f : Characters Z P) (g : G) (n : f.val g ≠ 1) :
    Nat.card (Characters Z P) ≤ Nat.card Z * Nat.card (Characters Z (P ⊔ zpowers g)) := by
  choose l h using c (f.val g) n
  let v (u : Characters Z P) := u.val / f.val ^ l (u.val g)
  have e (u : Characters Z P) : P ⊔ zpowers g ≤ (v u).ker := by
    simp only [sup_le_iff,zpowers_le]
    constructor
    · intro x m
      rw [MonoidHom.mem_ker]
      simp [v,MonoidHom.mem_ker.mp (u.property m),MonoidHom.mem_ker.mp (f.property m)]
    rw [MonoidHom.mem_ker]
    simp [v,h]
  let d : Characters Z P → Z × Characters Z (P ⊔ zpowers g) :=
    fun u => (u.val g,⟨v u,e u⟩)
  rw [←Nat.card_prod]
  apply Nat.card_le_card_of_injective d
  intro a b k
  have y : a.val g = b.val g := congrArg Prod.fst k
  have z : v a = v b := congrArg (fun p => p.2.val) k
  unfold v at z
  rw [y] at z
  exact Subtype.ext (div_left_inj.mp z)

theorem character_count (c : PrimeLine Z) (P : Subgroup G) :
    Nat.card (Characters Z P) ≤ P.index := by
  by_cases h : ∃ (f : Characters Z P) (g : G), f.val g ≠ 1
  · obtain ⟨f,g,m⟩ := h
    have u : P < P ⊔ zpowers g := lt_iff_le_not_ge.mpr ⟨le_sup_left,fun e =>
      m (f.property (e ((show zpowers g ≤ P ⊔ zpowers g from le_sup_right) (mem_zpowers _))))⟩
    have b := character_count c (P ⊔ zpowers g)
    exact (extend c f g m).trans ((Nat.mul_le_mul (relative c f g m) b).trans_eq
      (relIndex_mul_index u.le))
  push_neg at h
  haveI : Subsingleton (Characters Z P) :=
    ⟨fun a b => Subtype.ext (MonoidHom.ext fun g => (h a g).trans (h b g).symm)⟩
  exact (Nat.card_of_subsingleton (show Characters Z P from ⟨1,fun _ _ => rfl⟩)).le.trans
    (Nat.pos_of_ne_zero P.index_ne_zero_of_finite)
termination_by P.index
decreasing_by exact index_strictAnti u

end QIso.Supplement.Index
