import Quasigroup.SmallIntersection

/-! Locate orbit points and compute stabilizer generators for an arbitrary
finite action. The group need not act faithfully. -/
set_option autoImplicit false
namespace QIso.Position
open Schreier Short Glue
universe u v w r
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {Y : Type w} [MulAction G Y] [DecidableEq Y] [Fintype Y]
  (S : List G)

def fixes (y : Y) (g : G) : Bool := decide (g • y = y)

def generators (y : Y) := intersection (fixes y) S (Fintype.card Y)

def reps (y : Y) := tour (fixes y) S (Fintype.card Y)

def locate (y v : Y) := (reps S y).find? (fun g => decide (g • y = v))

omit [Fintype Y] in
theorem fixes_ok (y : Y) (g : G) : fixes y g = true ↔ g ∈ stabilizes y := decide_eq_true_iff

omit [DecidableEq Y] in
theorem small (y : Y) : Small (groupOf S) (stabilizes y) (Fintype.card Y) := by
  refine by_values (fun g : G => g • y) Nat.card_eq_fintype_card.le ?_
  intro g _ h _ e
  change g • y = h • y at e
  change (h⁻¹*g) • y = y
  rw [mul_smul,e,inv_smul_smul]

theorem stab (y : Y) :
    groupOf (generators S y) = groupOf S ⊓ stabilizes y :=
  intersection_result (fixes_ok y) (small S y)

theorem gen_bound (y : Y) :
    (generators S y).length ≤ 2*S.length*Fintype.card Y :=
  intersection_size (fixes_ok y) (small S y)

theorem tour_bound (y : Y) : (reps S y).length ≤ Fintype.card Y := by
  have h := (closed (fixes_ok y) (small S y)).1
  exact small S y _ h.inside h.unique

theorem found {y v : Y} {a : G} (h : locate S y v = some a) :
    a ∈ groupOf S ∧ a • y = v := by
  have T := (closed (fixes_ok y) (small S y)).1
  have hit := List.find?_some h
  exact ⟨T.inside a (List.mem_of_find?_eq_some h), of_decide_eq_true hit⟩

theorem covers {y : Y} {a : G} (ha : a ∈ groupOf S) :
    ∃ t, locate S y (a • y) = some t := by
  obtain ⟨fr,done⟩ := closed (fixes_ok y) (small S y)
  obtain ⟨t,ht,m⟩ := factor (fixes_ok y) fr done ha
  have e : (t⁻¹*a) • y = y := raw_le (fixes_ok y) done m
  rw [mul_smul,inv_smul_eq_iff] at e
  have hit : (locate S y (a • y)).isSome := List.find?_isSome.mpr
    ⟨t,ht,decide_eq_true e.symm⟩
  exact Option.isSome_iff_exists.mp hit

theorem missed {y v : Y} :
    locate S y v = none ↔ ¬∃ a ∈ groupOf S, a • y = v := by
  constructor
  · rintro h ⟨a,ha,rfl⟩
    obtain ⟨t,ht⟩ := covers S (y := y) ha
    rw [h] at ht
    contradiction
  intro h
  cases e : locate S y v with
  | none => rfl
  | some a => exact False.elim (h ⟨a,found S e⟩)

end QIso.Position
