import Quasigroup.SimpleSize

/-!
# Passing a maximum simple-factor size through table operations

A cap is expressed using all simple sections. The extension theorem
shows that checking a cap on a single composition series suffices.
No restriction on the sizes of cyclic factors is imposed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Diagonal Finset
universe u v
variable {G H T : Type u} [Group G] [Group H] [Group T] {b : ℝ}

def Cap (G : Type u) [Group G] (b : ℝ) : Prop :=
  ∀ (U T : Type u) [Group U] [Group T] [IsSimpleGroup T], Nonabelian T →
    ∀ (j : U →* G), Function.Injective j → ∀ (q : U →* T), Function.Surjective q →
      bits T ≤ b

theorem bits_mono [Finite H] (f : G →* H) (inj : Function.Injective f) : bits G ≤ bits H := by
  letI := Finite.of_injective _ inj
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective f inj))

theorem bits_onto [Finite G] (f : G →* H) (onto : Function.Surjective f) : bits H ≤ bits G := by
  letI := Finite.of_surjective _ onto
  rw [bits_extension f onto]
  exact le_add_of_nonneg_left (bits_nonneg _)

namespace Cap

theorem small [Finite G] (h : bits G ≤ b) : Cap G b := by
  intro U T _ _ _ _ j inj q onto
  letI := Finite.of_injective _ inj
  exact (bits_onto q onto).trans ((bits_mono j inj).trans h)

theorem soluble [IsSolvable G] : Cap G b := by
  intro U T _ _ _ na j inj q onto
  haveI := solvable_of_solvable_injective inj
  have h := (IsSimpleGroup.comm_iff_isSolvable (G := T)).mpr (solvable_of_surjective onto)
  obtain ⟨x,y,ne⟩ := na
  exact (ne (h x y)).elim

theorem restrict (h : Cap H b) (f : G →* H) (inj : Function.Injective f) : Cap G b :=
  fun U T _ _ _ na j i => h U T na (f.comp j) (inj.comp i)

theorem extend (f : G →* H) (ker : Cap f.ker b) (out : Cap H b) : Cap G b := by
  intro U T _ _ _ na j inj q onto
  let t := f.comp j
  by_cases le : t.ker ≤ q.ker
  · obtain ⟨d,hd⟩ := descend q t.rangeRestrict t.rangeRestrict_surjective
      (by rwa [MonoidHom.ker_rangeRestrict])
    apply out _ _ na t.range.subtype t.range.subtype_injective d
    intro x
    obtain ⟨u,rfl⟩ := onto x
    exact ⟨_,hd u⟩
  · let k : t.ker →* f.ker :=
      (j.comp t.ker.subtype).codRestrict _ (fun x => x.property)
    have hi : Function.Injective k := fun _ _ e => Subtype.ext
      (inj (congrArg (fun x : f.ker => x.val) e))
    have full := (visible q t.rangeRestrict onto t.rangeRestrict_surjective
      (by rwa [MonoidHom.ker_rangeRestrict])).1
    rw [MonoidHom.ker_rangeRestrict] at full
    exact ker _ _ na k hi _ full

theorem image (h : Cap G b) (f : G →* H) (onto : Function.Surjective f) : Cap H b := by
  intro U T _ _ _ na j inj q sur
  let K := j.range.comap f
  let e := MonoidHom.ofInjective inj
  let t := (f.comp K.subtype).codRestrict j.range (fun x => x.property)
  have full : Function.Surjective t := by
    intro x
    obtain ⟨y,hy⟩ := onto x.val
    exact ⟨⟨y,show f y ∈ j.range from hy.symm ▸ x.property⟩,Subtype.ext hy⟩
  exact h _ _ na K.subtype K.subtype_injective (q.comp (e.symm.toMonoidHom.comp t))
    (sur.comp (e.symm.surjective.comp full))

theorem projections {I : Type v} {V : I → Type u} [∀ i, Group (V i)]
    (S : Finset I) (f : ∀ i, G →* V i)
    (inj : ∀ x, (∀ i ∈ S, f i x = 1) → x = 1)
    (cost : ∀ i ∈ S, Cap (V i) b) : Cap G b := by
  induction S using Finset.induction_on generalizing G with
  | empty =>
    haveI : Subsingleton G := ⟨fun a c =>
      (inj a (by simp)).trans (inj c (by simp)).symm⟩
    exact soluble
  | @insert i S _ ih =>
    apply extend (f i) _ (cost i (mem_insert_self _ _))
    apply ih (fun k => (f k).comp (f i).ker.subtype) _ (fun k hk => cost k (mem_insert_of_mem hk))
    intro x hx
    apply Subtype.ext
    apply inj
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact x.property
    · exact hx k hk

theorem product {I : Type u} [Fintype I] {V : I → Type u} [∀ i, Group (V i)]
    (cost : ∀ i, Cap (V i) b) : Cap (∀ i, V i) b :=
  projections (G := ∀ i, V i) (V := V) univ (Pi.evalMonoidHom V) (fun _ h => funext fun i => h i (mem_univ _))
    (fun i _ => cost i)

theorem simple [IsSimpleGroup G] (h : Cap G b) (na : Nonabelian G) : bits G ≤ b :=
  h G G na (MonoidHom.id _) Function.injective_id (MonoidHom.id _) Function.surjective_id

end Cap
end QIso.Factors
