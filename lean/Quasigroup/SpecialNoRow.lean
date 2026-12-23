import Quasigroup.SpecialIncomparable

/-! No single row can be retained faithfully for these two central quotients of SL(6,7), although the entire class is faithful. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Subgroup Moving Separation
universe u
variable {G : Type u} [Group G]

structure NoRow (G : Type u) [Group G] : Prop where
  finite : Finite G
  perfect : Perfect (⊤ : Subgroup G)
  components : ∀ i, Quasi (Factor G i)
  full : ∀ i, Function.Surjective (twoMaps G i)
  joint : ∀ x y, (∀ i, twoMaps G i x = twoMaps G i y) → x = y
  equivalent : ∀ i j, Cut.scalar (twoMaps G) i = Cut.scalar (twoMaps G) j
  someRow : Cut.Choice (twoMaps G) {false}
  never : ∀ J, Cut.Choice (twoMaps G) J → ¬Function.Injective (Cut.sample (twoMaps G) J)

theorem no_row [Finite G] (q : Quasi G) (a : torsion G 2 ≠ ⊥) (b : torsion G 3 ≠ ⊥) :
    NoRow G := by
  have e (i j) := (same q i).trans (same q j).symm
  refine ⟨inferInstance,q.perfect,targets q,projects G,maps_separate,e,?_,insufficient q a b⟩
  refine ⟨fun i _ => ?_,by simp,fun i _ => ⟨false,by simp,e false i⟩⟩
  rw [same q]
  intro t
  letI := q.simple
  obtain ⟨w,h⟩ := exists_ne (1 : G ⧸ center G)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) w
  exact h ((QuotientGroup.eq_one_iff x).mpr (t.symm ▸ mem_top x))

open Matrix

theorem over_field {I : Type u} [Fintype I] [DecidableEq I]
    {K : Type u} [Field K] [Finite K] (i : I) (a b : K)
    (r : 5 ≤ Fintype.card I) (h : a ^ Fintype.card I = 1) (k : b ^ Fintype.card I = 1)
    (x : a^2 = 1) (y : b^3 = 1) (n : a ≠ 1) (m : b ≠ 1) :
    NoRow (SpecialLinearGroup I K) :=
  no_row (quasi r K) (present i h x n) (present i k y m)

theorem seven : NoRow (SpecialLinearGroup (Fin 6) (ZMod 7)) := by
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact over_field (0 : Fin 6) (6 : ZMod 7) 2 (by simp)
    (by rw [Fintype.card_fin]; decide) (by rw [Fintype.card_fin]; decide)
    (by decide) (by decide) (by decide) (by decide)

end QIso.Special
