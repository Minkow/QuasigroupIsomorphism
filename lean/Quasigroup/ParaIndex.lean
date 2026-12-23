import Quasigroup.ParaNeighbor

/-! The fixed-point count forces any bad prime to be two. It also
exhibits an element of the group interchanging the two families in that case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v}
  {G : Type w} [Group G] [DistribMulAction G (V I K)] {g h : G} {x y : V I K}

variable [DecidableEq I] [Fintype I] {a i j : I} {s : Shape K}
namespace Frame
variable (B : Frame (I := I) s G)

open MulAction
variable [Finite K] [Finite G] (q : Quadratic (I := I) s G)
    (p : ℕ) [Fact p.Prime] [CharP K p]

omit [DecidableEq I] [Finite G] in
theorem base_fixed (a : I) :
    point I K (1 : G) ∈ fixedPoints (thin G K a) (G ⧸ fixHalf G I K) := by
  intro u
  change point I K (u.val * 1) = _
  rw [mul_one]
  apply equal_plane
  intro x h
  obtain ⟨v,rfl⟩ := plane_iff.mp h
  have t : Thin (K := K) a u.val := u.property
  obtain ⟨w,_,e⟩ := t.step v
  rw [in_plane,inv_one,one_smul,e,Prod.snd_add,zero_add]

include B q

omit [Finite G] in
theorem at_most_two (a : I) :
    Nat.card (fixedPoints (thin G K a) (G ⧸ fixHalf G I K)) ≤ 2 := by
  let b := point I K (1 : G)
  let ev := fun z : fixedPoints (thin G K a) (G ⧸ fixHalf G I K) => decide (z.val = b)
  have h : Function.Injective ev := by
    rintro ⟨x,m⟩ ⟨y,n⟩ e
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective y
    apply Subtype.ext
    have t : point I K x = b ↔ point I K y = b := by
      simp only [ev,decide_eq_decide] at e
      exact e
    by_cases c : point I K x = b
    · exact c.trans (t.mp c).symm
    exact B.unique_other m c q n (mt t.mpr c)
  exact (Nat.card_le_card_of_injective _ h).trans (by simp)

theorem obstructed (a : I) (bad : p ∣ (fixHalf G I K).index) :
    p = 2 ∧ s.Skew ∧ ∃ g : G, point I K g ≠ point I K 1 ∧
      ∀ v ∈ plane I K g, v.1 a = 0 ∧ v.2 = Pi.single a (v.2 a) := by
  let X := G ⧸ fixHalf G I K
  have u := B.thin_prime q p a
  have f := base_fixed (K := K) (G := G) a
  have d : p ∣ Nat.card X := bad
  have b : p ∣ Nat.card (fixedPoints (thin G K a) X) :=
    Nat.modEq_zero_iff_dvd.mp ((u.card_modEq_card_fixedPoints X).symm.trans d.modEq_zero_nat)
  have l := (Nat.le_of_dvd (Finite.card_pos_iff.mpr ⟨⟨_,f⟩⟩) b).trans (B.at_most_two q a)
  obtain ⟨y,m,n⟩ := u.exists_fixed_point_of_prime_dvd_card_of_fixed_point X d f
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨le_antisymm l (Fact.out : p.Prime).two_le,B.skew m (Ne.symm n),
    g,Ne.symm n,fun _ h => ⟨B.off_axis m (Ne.symm n) q h,B.axis m h⟩⟩

end Frame
end QIso.Parabolic
