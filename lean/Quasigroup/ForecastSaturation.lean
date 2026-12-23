import Quasigroup.ForecastExplore

/-! The capped scan succeeds exactly on small groups. Every intermediate successful step either increases the cardinality or has already reached the whole group. -/
set_option autoImplicit false
namespace QIso.Forecast
open Finset Energy
universe u v w s t i j
variable {X : Type s} [AddCommGroup X] [DecidableEq X] {b r : ℕ} {S D : Finset X}

omit [AddCommGroup X] [DecidableEq X] in
theorem kept {M : Finset X} : keep b D = some M ↔ D.card ≤ b ∧ D = M := by
  unfold keep
  split <;> simp_all

theorem invariant (e : scan b S r = some D) :
    D.card ≤ b ∧ Within S D ∧ (r+1 ≤ D.card ∨ Reached S D) := by
  induction r generalizing D with
  | zero =>
    obtain ⟨c,rfl⟩ := kept.mp e
    exact ⟨c,start_within S,Or.inl (card_pos.mpr ⟨_,mem_insert_self _ _⟩)⟩
  | succ r ih =>
    rw [scan] at e
    cases h : scan b S r with
    | none => simp [h] at e
    | some P =>
      rw [h,Option.bind_some] at e
      obtain ⟨c,rfl⟩ := kept.mp e
      obtain ⟨_,w,k⟩ := ih h
      have g := grow_within w
      refine ⟨c,g,?_⟩
      by_cases y : grow P ⊆ P
      · exact Or.inr (by rw [Subset.antisymm y (retained _)]; exact fixed w y)
      have u : P.card < (grow P).card := card_lt_card ⟨retained P,y⟩
      rcases k with k|k
      · exact Or.inl (k.trans_lt u)
      exact (y (fun x a => (k x).mpr (g.2.2 a))).elim

theorem result (e : scan b S b = some D) : D.card ≤ b ∧ Reached S D := by
  obtain ⟨a,_,v|v⟩ := invariant e
  · omega
  exact ⟨a,v⟩

variable [Fintype (AddSubgroup.closure (S : Set X))]

omit [DecidableEq X] in
theorem inside (h : Within S D) :
    D.card ≤ Fintype.card (AddSubgroup.closure (S : Set X)) := by
  let f : D → AddSubgroup.closure (S : Set X) := fun x => ⟨x.val,h.2.2 x.property⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f
    (fun _ _ e => by have a := congrArg Subtype.val e; exact Subtype.ext a)

omit [DecidableEq X] in
theorem outside (h : Reached S D) :
    Fintype.card (AddSubgroup.closure (S : Set X)) ≤ D.card := by
  let f : AddSubgroup.closure (S : Set X) → D := fun x => ⟨x.val,(h x.val).mpr x.property⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f
    (fun _ _ e => by have a := congrArg Subtype.val e; exact Subtype.ext a)

theorem succeeds (h : Fintype.card (AddSubgroup.closure (S : Set X)) ≤ b) (r : ℕ) :
    ∃ D, scan b S r = some D := by
  induction r with
  | zero => exact ⟨_,kept.mpr ⟨(inside (start_within S)).trans h,rfl⟩⟩
  | succ r ih =>
    obtain ⟨D,e⟩ := ih
    rw [scan,e,Option.bind_some]
    exact ⟨_,kept.mpr ⟨(inside (grow_within (invariant e).2.1)).trans h,rfl⟩⟩

theorem scan_iff :
    (scan b S b).isSome = true ↔ Fintype.card (AddSubgroup.closure (S : Set X)) ≤ b := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨_,e⟩ => (outside (result e).2).trans (result e).1,fun h => succeeds h b⟩

end QIso.Forecast

