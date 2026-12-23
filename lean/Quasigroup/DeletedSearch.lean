import Quasigroup.DeletedSpace

/-! A balanced split of the deleted permutation representation.
The point stabilizer cannot swap the two value classes even when
the two labels are known only up to a constant shift. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicScan.Deleted
open Module Gluing Short
universe u v w r
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) V] {I : Type w} [Fintype I]

theorem cardinal (p b : ℕ) (hp : 0 < p) (h : 12*p ≤ b) :
    ∃ k, p ∣ k ∧ b ≤ 3*k ∧ 2*k < b := by
  refine ⟨p*(b/(3*p)+1),dvd_mul_right _ _,?_⟩
  have a := Nat.div_add_mod b (3*p)
  have d := Nat.mod_lt b (show 0 < 3*p by omega)
  rw [mul_assoc] at a
  rw [mul_add p,mul_one]
  omega

theorem sparse (A : Finset I) (h : 2*A.card < Fintype.card I) (σ : Equiv.Perm I) :
    ∃ i, i ∉ A ∧ σ i ∉ A := by
  by_contra! hz
  have bad : Aᶜ.card ≤ A.card := Finset.card_le_card_of_injOn σ
    (fun i hi => hz i (Finset.mem_compl.mp hi)) (Set.injOn_of_injective σ.injective)
  rw [Finset.card_compl] at bad
  omega

def mark (p : ℕ) [Fact p.Prime] (A : Finset I) (d : p ∣ A.card) : Space p I :=
  ⟨fun i => if i ∈ A then 1 else 0,by
    apply LinearMap.mem_ker.mpr
    change (∑ i : I, if i ∈ A then (1 : ZMod p) else 0) = 0
    rw [Finset.sum_ite_mem _ _ (fun _ => (1 : ZMod p)),Finset.univ_inter,Finset.sum_const,
      nsmul_eq_mul,mul_one]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr d⟩

theorem absent (A : Finset I) (d : p ∣ A.card) (i : I) :
    (mark p A d).val i = 0 ↔ i ∉ A := by simp [mark]

variable {H : Subgroup G} {Q : Space p I →ₗ[ZMod p] V} (m : Model H Q)
  (A : Finset I) (d : p ∣ A.card) (h : 2*A.card < Fintype.card I)

include m h in
theorem preserves_support {σ : Equiv.Perm I} {y : Space p I}
    (perm : ∀ i, y.val (σ i) = (mark p A d).val i) (same : Q y = Q (mark p A d)) (i : I) :
    σ i ∉ A ↔ i ∉ A := by
  obtain ⟨j,a,b⟩ := sparse A h σ
  have eq := equal m same (σ i) (σ j)
  rw [perm,perm,(absent A d j).mpr a,(absent A d (σ j)).mpr b,sub_self,sub_eq_zero] at eq
  rw [← absent A d,← absent A d,eq]

include m h in
theorem invariant_part :
    InvariantUnder ↥(H ⊓ stabilizes (Q (mark p A d)))
      (LinearMap.range (Q.comp (incl p A))).toAddSubgroup := by
  intro g x hx
  obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hx
  obtain ⟨σ,t⟩ := m.permutes g.val g.property.1
  obtain ⟨y,r,k⟩ := t (mark p A d)
  have fix : g.val • Q (mark p A d) = Q (mark p A d) := g.property.2
  have carry := preserves_support m A d h r (k.trans fix)
  obtain ⟨u,f,v⟩ := t (incl p A z)
  have supp : u.val ∈ support (ZMod p) (ZMod p) A := by
    intro i hi
    obtain ⟨j,rfl⟩ := σ.surjective i
    rw [f]
    exact z.val.property _ ((carry j).mp hi)
  exact ⟨⟨⟨u.val,supp⟩,u.property⟩,v⟩

include m in
theorem witness (room : 12*p ≤ Fintype.card I) :
    ∃ (x : V) (U : Submodule (ZMod p) V), Balanced p ↥(H ⊓ stabilizes x) U := by
  have big : 24 ≤ Fintype.card I := by have a := (Fact.out : p.Prime).two_le; omega
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨k,hk,a,b⟩ := cardinal p _ (Fact.out : p.Prime).pos room
  obtain ⟨T,_,ht⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset I)) (n := k) (by rw [Finset.card_univ]; omega)
  subst k
  have pos : T.Nonempty := Finset.card_pos.mp (by omega)
  have out : ∃ i, i ∉ T := by
    obtain ⟨i,hi,_⟩ := sparse T b (Equiv.refl _)
    exact ⟨i,hi⟩
  let U := LinearMap.range (Q.comp (incl p T))
  refine ⟨Q (mark p T hk),U,invariant_part m T hk b,?_⟩
  letI : Finite V := Finite.of_surjective Q m.onto
  letI : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  have low := ambient m
  have partD : finrank (ZMod p) U + 1 = T.card := rank_image m pos out
  have eq := U.finrank_quotient_add_finrank
  omega

variable [DecidableEq V] [Fintype V]
theorem success (S : List G) (model : Model (groupOf S) Q)
    (room : 12*p ≤ Fintype.card I) {L : List V} (all : ∀ x, x ∈ L) :
    (search S L).isSome = true :=
  (search_iff S p all).mpr (witness model room)

end QIso.CyclicScan.Deleted
