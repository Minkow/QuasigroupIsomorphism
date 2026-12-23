import Quasigroup.TameFamily
import Mathlib.GroupTheory.SchurZassenhaus

/-! Split the preimage of the entire test group at once. This
is a statement of existence for finite groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type v} [Group W] {π : G →* W}

variable {I : Type w} {s : I → W} {q : ℕ}

theorem section_of_coprime [Finite G] [Finite W] (π : G →* W)
    (sur : Function.Surjective π) (cop : Nat.Coprime (Nat.card π.ker) (Nat.card W)) :
    ∃ j : W →* G, ∀ w, π (j w) = w := by
  have e : π.ker.index = Nat.card W := by
    rw [index_ker,MonoidHom.range_eq_top.mpr sur,Subgroup.card_top]
  obtain ⟨H,c⟩ := exists_right_complement'_of_coprime (N := π.ker) (e.symm ▸ cop)
  have small : (π.restrict H).ker = ⊥ := by
    apply bot_unique
    intro x m
    exact mem_bot.mpr (Subtype.ext (Subgroup.disjoint_def.mp c.disjoint
      (show x.val ∈ π.ker from m) x.property))
  have b := (Nat.bijective_iff_injective_and_card (π.restrict H)).mpr
    ⟨(MonoidHom.ker_eq_bot_iff _).mp small,c.symm.index_eq_card.symm.trans e⟩
  let a := MulEquiv.ofBijective (π.restrict H) b
  exact ⟨H.subtype.comp a.symm.toMonoidHom,fun w => a.apply_symm_apply w⟩

variable [Finite G] [Finite W] [Fact p.Prime] (π : G →* W)
    (sur : Function.Surjective π) (pg : IsPGroup p π.ker)
include sur pg

theorem split_subgroup (J : Subgroup W) (cop : ¬ p ∣ Nat.card J) :
    ∃ j : J →* G, ∀ w, π (j w) = w.val := by
  let H := J.comap π
  let f : H →* J := (π.restrict H).codRestrict J (fun x => x.property)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,h⟩ := sur y.val
    exact ⟨⟨x,show π x ∈ J by rw [h]; exact y.property⟩,Subtype.ext h⟩
  have per : IsPGroup p f.ker := by
    intro x
    have m : x.val.val ∈ π.ker :=
      congrArg Subtype.val (show f x.val = 1 from x.property)
    obtain ⟨n,e⟩ := pg ⟨_,m⟩
    exact ⟨n,Subtype.ext (Subtype.ext (congrArg (fun u : π.ker => u.val) e))⟩
  obtain ⟨n,e⟩ := IsPGroup.iff_card.mp per
  have c : Nat.Coprime (Nat.card f.ker) (Nat.card J) := by
    rw [e]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr cop).pow_left _
  obtain ⟨j,a⟩ := section_of_coprime f onto c
  exact ⟨H.subtype.comp j,fun w => congrArg Subtype.val (a w)⟩

theorem split_tests (comm : ∀ i j, Commute (s i) (s j))
    (cop : Nat.Coprime p q) (per : ∀ i, s i ^ q = 1) :
    ∃ j : closure (Set.range s) →* G, ∀ w, π (j w) = w.val :=
  split_subgroup π sur pg _ (Gluing.Patch.tame_closure comm
    (fun i => cop.coprime_dvd_right (orderOf_dvd_of_pow_eq_one (per i))))

end QIso.Cross
