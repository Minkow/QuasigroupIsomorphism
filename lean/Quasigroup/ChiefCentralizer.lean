import Quasigroup.ChiefBudget

/-! A maximal paid subgroup of the quotient has a preimage whose
centralizer is precisely the chosen abelian normal subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors
universe u v w
variable {G : Type u} [Group G] {A B C J Z : Subgroup G}
    {β : ℕ}

variable {Q : Type v} [Group Q] {π : G →* Q} {R T : Subgroup Q}

structure Largest (Z : Subgroup G) : Prop where
  normal : Z.Normal
  comm : Z ≤ cent Z
  maximal : ∀ U : Subgroup G, U.Normal → U ≤ cent U → Z ≤ U → U ≤ Z

theorem largest (G : Type u) [Group G] [Finite G] : ∃ Z : Subgroup G, Largest Z := by
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun L : Subgroup G => (L : Set G)) SetLike.coe_injective
  let s := {Z : Subgroup G | Z.Normal ∧ Z ≤ cent Z}
  obtain ⟨Z,⟨norm,ab⟩,mx⟩ := (Set.toFinite s).exists_maximalFor id s
    ⟨⊥,inferInstance,bot_le⟩
  exact ⟨Z,norm,ab,fun U n c e => mx (j := U) ⟨n,c⟩ e⟩

theorem from_map (ker : π.ker ≤ J) (le : T ≤ J.map π) : T.comap π ≤ J :=
  (comap_mono le).trans_eq (comap_map_eq_self ker)

theorem map_cent (sur : Function.Surjective π) (R : Subgroup Q) :
    (cent (R.comap π)).map π ≤ cent R := by
  rintro _ ⟨x,m,rfl⟩
  apply mem_centralizer_iff.mpr
  intro y hy
  obtain ⟨t,rfl⟩ := sur y
  rw [←map_mul,←map_mul]
  exact congrArg π (mem_centralizer_iff.mp m t hy)

theorem larger (sur : Function.Surjective π) (mx : Largest π.ker)
    (price : Price Q β) [Finite Q] [IsSolvable Q] (r : Paid R β)
    (good : R ≤ (cent π.ker).map π)
    (bad : ¬ cent (R.comap π) ≤ π.ker) :
    ∃ R' : Subgroup Q, R < R' ∧ R' ≤ (cent π.ker).map π ∧ Paid R' β := by
  letI := r.normal
  have k : π.ker ≤ cent (R.comap π) := cent_flip (from_map mx.comm good)
  have m : (cent (R.comap π)).map π ≠ ⊥ := mt (Subgroup.map_eq_bot_iff _).mp bad
  have n : (cent (R.comap π)).Normal := inferInstance
  obtain ⟨T,t,h⟩ := Socle.atom_inside (n.map π sur) m
  letI := h.normal
  have fresh : ¬ T ≤ R := by
    intro le
    have c : T.comap π ≤ cent (T.comap π) :=
      (from_map k t).trans (centralizer_le (comap_mono le : T.comap π ≤ R.comap π))
    have e := mx.maximal _ inferInstance c (ker_le_comap π T)
    apply h.nonzero
    exact (map_comap_eq_self_of_surjective sur T).symm.trans ((Subgroup.map_eq_bot_iff _).mpr e)
  refine ⟨R ⊔ T,lt_of_le_of_ne le_sup_left (fun e => fresh
    ((le_sup_right : T ≤ R ⊔ T).trans_eq e.symm)),?_,r.add price h fresh
      (t.trans (map_cent sur _))⟩
  exact sup_le good (t.trans (map_mono (centralizer_le (ker_le_comap π R))))

theorem terminal [Finite Q] [IsSolvable Q] (sur : Function.Surjective π)
    (mx : Largest π.ker) (price : Price Q β) :
    ∃ R : Subgroup Q, Paid R β ∧ R.comap π ≤ cent π.ker ∧
      cent (R.comap π) ≤ π.ker := by
  letI : Finite (Subgroup Q) :=
    Finite.of_injective (fun L : Subgroup Q => (L : Set Q)) SetLike.coe_injective
  let s := {R : Subgroup Q | R ≤ (cent π.ker).map π ∧ Paid R β}
  obtain ⟨R,⟨le,r⟩,maximal⟩ := (Set.toFinite s).exists_maximalFor id s
    ⟨⊥,bot_le,Paid.empty Q β⟩
  refine ⟨R,r,from_map mx.comm le,?_⟩
  by_contra bad
  obtain ⟨T,t,m,h⟩ := larger sur mx price r le bad
  exact t.not_ge (maximal (j := T) ⟨m,h⟩ t.le)

end QIso.Soluble.Linear
