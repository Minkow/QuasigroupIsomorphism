import Quasigroup.WordIso

/-! A shorter and stronger form of (F16). Maximize the number of
original indices covered by a coset, counting each index only once.
Every index is hit and no zero vector ever has to be subtracted. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words.Table
open Finset
universe u v w t
variable {A : Type u} {V : Type u} [AddCommGroup V] {s r : ℕ} {R : Rules A s}
    (T : Table R V r) {I : Type v} {P : Type w}

theorem self_block (cap : 1+r ≤ s) (a : A) : a ∈ T.block a := by
  have b := T.short 0
  have h := R.add (x := {a}) (y := {a}) (by simp; omega) (by simp; omega)
    (R.refl _ (by simp; omega)) T.zero
  rw [add_zero] at h
  exact ⟨0,R.symm (by simp; omega) (by simp; omega) h⟩

/-- The names carried by nonzero letters. -/
def At (π : A → Option P) (v : A) (d : P) (h : V) :=
  ∃ a : A, π a = some d ∧ T.Matches a v h

def Hit (π : A → Option P) (v : A) (d : P) := ∃ h, T.At π v d h

def taken (π : A → Option P) (D : Finset I) (name : I → P) (v : A) :=
  D.filter fun x => T.Hit π v (name x)

theorem largest [Fintype A] [Nonempty A] [DecidableEq I] (cap : 1+r ≤ s)
    (π : A → Option P) (D : Finset I) (name : I → P)
    (cover : ∀ i ∈ D, ∃ a, π a = some (name i)) :
    ∃ v : A, (∀ w, (T.taken π D name w).card ≤ (T.taken π D name v).card) ∧
      D.card ≤ Nat.card (Set.range T.block) * (T.taken π D name v).card := by
  let U := T.taken π D name
  obtain ⟨v,_,le⟩ := exists_max_image univ (fun w => (U w).card) univ_nonempty
  let Q := Set.range T.block
  letI := Fintype.ofFinite Q
  let origin (q : Q) := q.property.choose
  have mark (q : Q) : T.block (origin q) = q.val := q.property.choose_spec
  have sub : D ⊆ univ.biUnion (fun q : Q => U (origin q)) := by
    intro i hi
    obtain ⟨a,e⟩ := cover i hi
    let q : Q := ⟨T.block a,a,rfl⟩
    have h : origin q ∈ T.block a := by
      rw [← show T.block (origin q) = T.block a from mark q]
      exact T.self_block cap _
    obtain ⟨u,m⟩ := h
    exact mem_biUnion.mpr ⟨q,mem_univ q,mem_filter.mpr ⟨hi,u,a,e,m⟩⟩
  refine ⟨v,fun w => le w (mem_univ _),(card_le_card sub).trans ?_⟩
  rw [Nat.card_eq_fintype_card,← card_univ]
  exact card_biUnion_le_card_mul _ _ _ (fun _ _ => le _ (mem_univ _))

end QIso.Words.Table
