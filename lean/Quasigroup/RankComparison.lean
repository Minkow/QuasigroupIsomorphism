import Quasigroup.GenerateLines

/-! If projective dependence implies matroid dependence, the rank
difference can only increase under inclusion. Equality for a spanning
set is therefore enough. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R Q : Rank X} {S T : Finset X}

theorem compare_increments (inc : S ⊆ T)
    (test : ∀ U ⊆ T, ∀ x ∈ T, Q.Has U x → R.Has U x) :
    R.r T + Q.r S ≤ Q.r T + R.r S := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases done : T ⊆ S
    · rw [Subset.antisymm done inc,add_comm]
    obtain ⟨x,xt,xs⟩ := not_subset.mp done
    have le : S ⊆ T.erase x := fun y hy =>
      mem_erase.mpr ⟨fun e => xs (e ▸ hy),inc hy⟩
    have sub := erase_subset x T
    have prev := ih _ (erase_ssubset xt) le (fun U h y hy => test _ (h.trans sub) y (sub hy))
    have up := Q.mono sub
    by_cases fr : Q.Has (T.erase x) x
    · have e := test _ sub x xt fr
      rw [Has,insert_erase xt] at e
      omega
    have step := gain fr
    have cap := R.one_more (T.erase x) x
    rw [insert_erase xt] at step cap
    omega

theorem compare_equal (inc : S ⊆ T)
    (test : ∀ U ⊆ T, ∀ x ∈ T, Q.Has U x → R.Has U x)
    (top : Q.r T ≤ R.r T) : Q.r S = R.r S := by
  have up := compare_increments inc test
  have low := compare_increments (empty_subset S)
    (R := R) (Q := Q) (fun U h x hx => test U (h.trans inc) x (inc hx))
  rw [empty,empty] at low
  omega

namespace Scene
variable [Fintype X] {h r n : ℕ} {P B : Finset X} (D : R.Scene h r n)
    {a : X} {c : R.Code h r}

omit [Fintype X] in
theorem supporting_basis (R : Rank X) (P : Finset X) :
    ∃ B ⊆ P, R.r B = B.card ∧ R.Spans B P := by
  obtain ⟨L,le,g,z,_⟩ := R.list_basis ∅ P
  rw [union_empty] at z
  rw [Adds,union_empty,empty,add_zero] at g
  exact ⟨L.toFinset,le,le_antisymm (R.cap _) (L.toFinset_card_le.trans_eq g.symm),z⟩

omit [Fintype X] in
theorem basis_nonloop (full : R.r B = B.card) (aB : a ∈ B) :
    ¬R.Has ∅ a := by
  intro loop'
  have at' := loop'.up (empty_subset (B.erase a))
  rw [Has,insert_erase aB,full] at at'
  have := R.cap (B.erase a)
  have := card_lt_card (erase_ssubset aB)
  omega

theorem contains (inP : a ∈ P) (nonzero : ¬ R.Has ∅ a) :
    D.InFlat P (D.point a) := by
  refine ⟨?_,D.joint.member (mem_image_of_mem _ inP)⟩
  have e := D.supply.original_has (S := ∅) (by have := D.ranks; simp; omega) a
  rw [image_empty] at e
  exact mt e.mp nonzero

theorem restrict_flat (small : P.card ≤ r) (sub : B ⊆ P) (spans : R.Spans B P)
    (flat : D.InFlat P c) : D.InFlat B c := by
  refine ⟨flat.1,flat.2.replace ?_⟩
  intro x hx
  obtain ⟨y,hp,rfl⟩ := mem_image.mp hx
  exact (D.supply.original_has (by have := card_le_card sub; have := D.window; omega) _).mpr
    (spans y hp)

theorem grow_flat (sub : B ⊆ P) (flat : D.InFlat B c) : D.InFlat P c :=
  ⟨flat.1,flat.2.up (image_mono _ sub)⟩

end Scene
end QIso.Geometry.Rank
