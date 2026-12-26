import Supplement.Abelian.Difference

/-!
# Independent labels on vertices and unordered pairs

The first additive reader isolates one edge, including its orientation,
and kills every vertex. After cancelling the edge sums a second reader
recovers one vertex at a time. The edge and vertex alphabets may differ.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G]
open Finset
universe t
variable {I : Type v} [Fintype I] {T : Type t}
variable {U : Type w}

theorem labels (A : AddSubgroup V) [Finite A] (f : I → I → T → V) (g : I → U → V)
    (mem : ∀ i j a, f i j a ∈ A) (one : ∀ i a, g i a ∈ A)
    (point : ∀ i, ∃ Q : V →+ V, Function.Injective (fun a => Q (g i a)) ∧
      ∀ j, j ≠ i → ∀ a, Q (g j a) = 0)
    (read : ∀ i j, i ≠ j → ∃ P : V →+ V, Function.Injective (fun a => P (f i j a)) ∧
      (∀ u v a, (u ≠ i ∧ v ≠ i) ∨ (u ≠ j ∧ v ≠ j) → P (f u v a) = 0) ∧
      ∀ k a, P (g k a) = 0) :
    Nat.card T ^ (Fintype.card I).choose 2 * Nat.card U ^ Fintype.card I ≤ Nat.card A := by
  let J := powersetCard 2 (univ : Finset I)
  have q (s : J) := (mem_powersetCard.mp s.property).2
  choose i j h e using fun s : J => card_eq_two.mp (q s)
  let F (b : J → T) (s : J) := f (i s) (j s) (b s)
  let G (b : I → U) := ∑ t : I, g t (b t)
  let code (b : (J → T) × (I → U)) : A := ⟨(∑ s : J, F b.1 s) + G b.2,
    A.add_mem (A.sum_mem (fun _ _ => mem _ _ _)) (A.sum_mem (fun _ _ => one _ _))⟩
  have edges (a b : (J → T) × (I → U)) (u : code a = code b) : a.1 = b.1 := by
    funext s
    obtain ⟨P,k,c,d⟩ := read _ _ (h s)
    have get (z : (J → T) × (I → U)) : P (code z).val = P (f (i s) (j s) (z.1 s)) := by
      have v : P (G z.2) = 0 := by
        rw [show G z.2 = ∑ t : I, g t (z.2 t) from rfl,map_sum]
        exact sum_eq_zero (fun t _ => d _ _)
      change P ((∑ t : J, F z.1 t) + G z.2) = _
      rw [map_add,v,add_zero,map_sum,sum_eq_single_of_mem s (mem_univ _)]
      intro t _ n
      apply c
      by_contra bad
      apply n
      apply Subtype.ext
      symm
      apply eq_of_subset_of_card_le _ (by rw [q,q])
      rw [e s,e t]
      simp only [subset_iff,mem_insert,mem_singleton]
      grind
    exact k ((get a).symm.trans ((congrArg (fun w : A => P w.val) u).trans (get b)))
  have inj : Function.Injective code := by
    intro a b u
    have w := edges a b u
    have z : G a.2 = G b.2 := by
      have y : (∑ t : J, F a.1 t) + G a.2 = (∑ t : J, F b.1 t) + G b.2 :=
        congrArg Subtype.val u
      rw [w] at y
      exact add_left_cancel y
    refine Prod.ext w (funext fun r => ?_)
    obtain ⟨Q,k,c⟩ := point r
    have get (v : I → U) : Q (G v) = Q (g r (v r)) := by
      unfold G
      rw [map_sum,sum_eq_single_of_mem r (mem_univ _)]
      exact fun t _ d => c t d _
    exact k ((get _).symm.trans ((congrArg Q z).trans (get _)))
  have w := Nat.card_le_card_of_injective _ inj
  simpa only [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := J),
    Nat.card_eq_fintype_card (α := I),J,Fintype.card_coe,card_powersetCard,card_univ] using w

end QIso.Supplement.Commuting
