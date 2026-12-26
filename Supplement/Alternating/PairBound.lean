import Supplement.Alternating.Signs

/-!
# A quadratic dimension bound from disjoint pairs

For each two-element subset, choose a weight nontrivial on the pair.
Independent inversions arrange that exactly these two coordinates are
marked. Other coordinates need not have eigenvalue one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Module Finset
universe u v w
variable {C : Type u} [Field C] {Z : Type v} [AddCommGroup Z] [Module C Z]
  {I : Type w} {k : ℕ}

theorem pair_bound [Fintype I] [IsAlgClosed C] [FiniteDimensional C Z]
    (X Y : I → Z ≃ₗ[C] Z) (per : ∀ i, X i ^ k = 1)
    (odd : Odd k) (good : (k : C) ≠ 0) (comm : ∀ i j z, X i (X j z) = X j (X i z))
    (inv : ∀ i z, X i (Y i z) = Y i ((X i)⁻¹ z))
    (other : ∀ i j, i ≠ j → ∀ z, X i (Y j z) = Y j (X i z))
    (motion : ∀ i j, i ≠ j → ∃ v, delta (X i) (delta (X j) v) ≠ 0) :
    (Fintype.card I).choose 2 ≤ finrank C Z := by
  let J := powersetCard 2 (univ : Finset I)
  have get (s : J) : ∃ (z : Z) (b : I → C), z ≠ 0 ∧
      (∀ i, X i z = b i • z) ∧ ∀ i, marked (b i) ↔ i ∈ s.val := by
    obtain ⟨i,j,ij,eq⟩ := card_eq_two.mp (mem_powersetCard.mp s.property).2
    obtain ⟨v,a,nv,h,u,w⟩ := pair_weight X per good comm i j (motion i j ij)
    have act : ∀ l ∈ s.val, a l ≠ 1 := by
      intro l hl
      rw [eq,mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact u
      exact w
    obtain ⟨z,b,n,f,_,r⟩ := prescribe X Y per odd inv other s.val nv h act univ
    exact ⟨z,b,n,f,fun l => r l (mem_univ _)⟩
  choose z a t using get
  have sep (s t' : J) (ne : s ≠ t') : ∃ i, a s i ≠ a t' i := by
    by_contra! e
    apply ne
    apply Subtype.ext
    apply Finset.ext
    intro i
    rw [←(t s).2.2 i,←(t t').2.2 i,e i]
  have h := (independent (fun i => (X i).toLinearMap) z a
    (fun s => (t s).1) (fun s => (t s).2.1) sep).fintype_card_le_finrank
  simpa only [J,Fintype.card_coe,card_powersetCard,card_univ] using h

end QIso.Supplement.Alternating
