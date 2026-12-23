import Quasigroup.CrossOrder

/-! Construct a simultaneous lift and check faithfulness on its
generated subgroup, including when some images coincide. -/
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

theorem Lift.exists_of_section (comm : ∀ i j, Commute (s i) (s j))
    (per : ∀ i, s i ^ q = 1) (j : closure (Set.range s) →* G)
    (eq : ∀ w, π (j w) = w.val) : Nonempty (Lift π s q) := by
  let t : I → closure (Set.range s) := fun i => ⟨s i,subset_closure (Set.mem_range_self i)⟩
  have le : closure (Set.range (j ∘ t)) ≤ j.range := by
    apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  refine ⟨⟨j ∘ t,fun i => eq (t i),fun a b => ?_,fun i => ?_,?_⟩⟩
  · have c : Commute (t a) (t b) := Subtype.ext (comm a b).eq
    exact c.map j
  · rw [Function.comp_apply,←map_pow,show t i ^ q = 1 from Subtype.ext (per i),map_one]
  intro u v e
  change π u.val = π v.val at e
  obtain ⟨a,r⟩ := le u.property
  obtain ⟨b,w⟩ := le v.property
  rw [←r,←w,eq,eq] at e
  exact Subtype.ext (r.symm.trans ((congrArg j (Subtype.ext e)).trans w))

theorem lift_family [Finite G] [Finite W] [Fact p.Prime] (π : G →* W)
    (sur : Function.Surjective π) (pg : IsPGroup p π.ker)
    (comm : ∀ i j, Commute (s i) (s j))
    (cop : Nat.Coprime p q) (per : ∀ i, s i ^ q = 1) : Nonempty (Lift π s q) := by
  obtain ⟨j,eq⟩ := split_tests π sur pg comm cop per
  exact Lift.exists_of_section comm per j eq

theorem Lift.range_eq (d : Lift π s q) :
    (closure (Set.range d.t)).map π = closure (Set.range s) := by
  rw [MonoidHom.map_closure,←Set.range_comp,show π ∘ d.t = s from funext d.change]

theorem Lift.card [Finite G] [Finite W] (d : Lift π s q) :
    Nat.card (closure (Set.range d.t)) = Nat.card (closure (Set.range s)) := by
  rw [←d.range_eq]
  apply Nat.card_congr
  apply Equiv.ofBijective (π.subgroupMap _)
  exact ⟨fun _ _ e => d.faithful (congrArg Subtype.val e),π.subgroupMap_surjective _⟩

end QIso.Cross
