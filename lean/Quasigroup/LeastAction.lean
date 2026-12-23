import Quasigroup.FactorTheorem

/-!
# The least-index action and the product clause in Maróti's theorem

In a product action of degree n ≥ 2^r the induced action on the r
letters is too small. A nonabelian simple group in its least action
therefore lies in the base. For m ≤ 4, one base projection is again
too small. For m ≥ 5, the normal alternating power forces alternating
type. The argument includes binary product actions.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Overlap Diagonal Equiv Subgroup
universe u v
variable {T : Type u} [Group T] {C : Type v} [Group C]

theorem least_maximal [Nontrivial T] [Finite T] (A : Subgroup T) (ne : A ≠ ⊤)
    (min : A.index = leastIndex T) : IsCoatom A := by
  refine ⟨ne,fun B lt => ?_⟩
  by_contra bad
  have lo : A.index ≤ B.index := min.trans_le (leastIndex_le bad)
  have h₁ := relIndex_mul_index lt.le
  have pos : 0 < B.index := Nat.pos_of_ne_zero B.index_ne_zero_of_finite
  have p : 0 < A.relIndex B := Nat.pos_of_ne_zero (index_ne A B)
  have ne₁ : A.relIndex B ≠ 1 := fun e => lt.not_ge (relIndex_eq_one.mp e)
  have high := lt_mul_of_one_lt_left pos (show 1 < A.relIndex B by omega)
  omega

theorem simple_dichotomy [IsSimpleGroup T] (f : T →* C) :
    Function.Injective f ∨ ∀ t, f t = 1 := by
  rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with h|h
  · exact .inl ((MonoidHom.ker_eq_bot_iff _).mp h)
  · exact .inr fun x => MonoidHom.mem_ker.mp (by rw [h]; trivial)

structure ProductAction (T : Type u) [Group T] (n : ℕ) where
  m : ℕ
  r : ℕ
  pos : 0 < r
  degree : 2^r ≤ n
  topAction : T →* Perm (Fin r)
  base : topAction.ker →* (Fin r → Perm (Fin m))
  faithful : Function.Injective base
  power : (Fin r → Alt m) →* T
  embed : Function.Injective power
  normal : power.range.Normal

namespace ProductAction
variable [IsSimpleGroup T] (D : ProductAction T (leastIndex T))

theorem base_only : D.topAction.ker = ⊤ := by
  rcases simple_dichotomy D.topAction with hi|ht
  · have h := leastIndex_action D.topAction hi
    rw [Fintype.card_fin] at h
    exact False.elim ((Nat.lt_two_pow_self (n := D.r)).not_ge (D.degree.trans h))
  · exact top_unique (fun t _ => MonoidHom.mem_ker.mpr (ht t))

theorem on_letter : leastIndex T ≤ D.m := by
  let into : T →* D.topAction.ker :=
    (MonoidHom.id T).codRestrict _ (fun _ => by rw [D.base_only]; trivial)
  let f := D.base.comp into
  have inj : Function.Injective f := D.faithful.comp (fun x y e => congrArg Subtype.val e)
  by_contra! low
  obtain ⟨x,ne⟩ := exists_ne (1 : T)
  apply ne
  apply inj
  rw [map_one]
  funext i
  let c := (Pi.evalMonoidHom (fun _ : Fin D.r => Perm (Fin D.m)) i).comp f
  rcases simple_dichotomy c with hi|ht
  · exact False.elim (low.not_ge (by simpa using leastIndex_action c hi))
  exact ht x

theorem alternating (large : 5 ≤ leastIndex T) : Alternating T D.m := by
  have h5 := large.trans D.on_letter
  letI : Nontrivial (Alt D.m) :=
    alternatingGroup.nontrivial_of_three_le_card (by rw [Fintype.card_fin]; omega)
  let i : Fin D.r := ⟨0,D.pos⟩
  have full : D.power.range = ⊤ := by
    refine D.normal.eq_bot_or_eq_top.resolve_left ?_
    intro hz
    obtain ⟨x,hx⟩ := exists_ne (1 : Alt D.m)
    let u := fun _ : Fin D.r => x
    have h : D.power u ∈ D.power.range := ⟨_,rfl⟩
    rw [hz,mem_bot] at h
    exact hx (congrFun (D.embed (h.trans (map_one D.power).symm)) i)
  let e := MulEquiv.ofBijective D.power ⟨D.embed,MonoidHom.range_eq_top.mp full⟩
  let q := (Pi.evalMonoidHom (fun _ : Fin D.r => Alt D.m) i).comp e.symm.toMonoidHom
  have onto : Function.Surjective q := fun x =>
    ⟨e (fun _ => x),congrFun (e.symm_apply_apply _) i⟩
  have hi : Function.Injective q := by
    apply (simple_dichotomy q).resolve_right
    intro h
    obtain ⟨x,hx⟩ := exists_ne (1 : Alt D.m)
    obtain ⟨y,rfl⟩ := onto x
    exact hx (h y)
  exact ⟨h5,⟨MulEquiv.ofBijective q ⟨hi,onto⟩⟩⟩

end ProductAction
end QIso.Factors
