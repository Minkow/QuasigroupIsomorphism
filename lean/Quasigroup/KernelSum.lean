import Quasigroup.KernelCut

/-! Distinct minimal common kernels form a direct sum. To read one
summand, annihilate each other summand in turn. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {D : Subring (End M)} {U V : AddSubgroup M} {f : End M}

variable {B : I → AddSubgroup M} (comm : Commutative D)
    (good : ∀ i, Atom D (B i)) (inj : Function.Injective B)

def Separates (B : I → AddSubgroup M) :=
  ∀ i j, i ≠ j → ∃ f : End M, (∀ k, ∀ x ∈ B k, f x ∈ B k) ∧
    KillsOn f (B j) ∧ ∀ x ∈ B i, f x = 0 → x = 0

include comm good inj in
theorem atoms_separate : Separates B := by
  intro i j ne
  obtain ⟨f,m,kill,left⟩ := (good i).separates (good j) (inj.ne ne)
  exact ⟨f,fun k _ a => (good k).closed.preserves (comm f m) a,kill,left⟩

theorem separate_sum (s : Separates B) (i : I) (L : Finset I) (hi : i ∉ L)
    (x : I → M) (valid : ∀ j, x j ∈ B j) (eq : x i + ∑ j ∈ L, x j = 0) :
    x i = 0 := by
  induction L using Finset.induction_on generalizing x with
  | empty => simpa using eq
  | @insert j L hj ih =>
    rw [Finset.mem_insert,not_or] at hi
    obtain ⟨f,preserve,kill,left⟩ := s i j hi.1
    apply left _ (valid i)
    rw [Finset.sum_insert hj] at eq
    have e := congrArg f eq
    rw [map_add,map_add,kill _ (valid j),zero_add,map_sum,map_zero] at e
    exact ih hi.2 (fun k => f (x k))
      (fun k => preserve k _ (valid k)) e

variable [Fintype I]

def total (B : I → AddSubgroup M) : (∀ i, B i) →+ M :=
  AddMonoidHom.mk' (fun x => ∑ i, (x i).val)
    (by intro x y; exact Finset.sum_add_distrib)

theorem Separates.injective (s : Separates B) : Function.Injective (total B) := by
  suffices h : ∀ x, total B x = 0 → x = 0 by
    intro x y e
    exact sub_eq_zero.mp (h _ (by rw [map_sub,e,sub_self]))
  intro x e
  funext i
  apply Subtype.ext
  refine separate_sum s i (Finset.univ.erase i)
    (Finset.notMem_erase _ _) (fun j => (x j).val) (fun j => (x j).property) ?_
  exact (Finset.add_sum_erase _ (fun j => (x j).val) (Finset.mem_univ i)).trans e

include comm good inj in
theorem total_injective : Function.Injective (total B) :=
  (atoms_separate comm good inj).injective

theorem Separates.size [Finite M] (s : Separates B) (pos : ∀ i, B i ≠ ⊥) :
    2^Nat.card I ≤ Nat.card M := by
  apply le_trans _ (Nat.card_le_card_of_injective _ s.injective)
  rw [Nat.card_pi,Nat.card_eq_fintype_card (α := I),←Finset.card_univ,←Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  haveI := (B i).nontrivial_iff_ne_bot.mpr (pos i)
  exact Finite.one_lt_card

theorem within_total (i : I) {x : M} (m : x ∈ B i) : x ∈ (total B).range := by
  let v : ∀ j, B j := Pi.single i ⟨x,m⟩
  refine ⟨v,?_⟩
  change ∑ j, (v j).val = x
  unfold v
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ ne
    rw [Pi.single_eq_of_ne ne]
    rfl
  simp

include good in
theorem positive [Nonempty I] : (total B).range ≠ ⊥ := by
  intro e
  obtain ⟨i⟩ := ‹Nonempty I›
  apply (good i).pos
  apply bot_unique
  rw [←e]
  exact fun _ h => within_total i h

end QIso.Soluble.Linear
