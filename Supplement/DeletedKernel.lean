import Supplement.DeletedDescent

/-!
# The kernel and projective faithfulness

A constant in the augmentation kernel is nonzero only in a modular
degree. To test scalar permutations we use an unmarked letter before
and after the permutation. This works also when minus one equals one.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Module CyclicScan Finset
universe u v w t
variable {p : ℕ} {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] {K : Type w} [Field K] [Module K V]
  {I : Type t} [Fintype I] {ρ : G →* AddAut V} {F : Aug K I →ₗ[K] V}

theorem constant_iff [CharP K p] (c : K) :
    (fun _ : I => c) ∈ Aug K I ↔ p ∣ Fintype.card I ∨ c = 0 := by
  rw [LinearMap.mem_ker]
  change (∑ _ : I, c) = 0 ↔ _
  rw [sum_const,card_univ,nsmul_eq_mul,mul_eq_zero,CharP.cast_eq_zero_iff K p]

theorem injective_iff [CharP K p] (m : Model ρ F) :
    Function.Injective F ↔ ¬p ∣ Fintype.card I := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by have := m.letters; omega)
  obtain ⟨i⟩ := ‹Nonempty I›
  constructor
  · intro h div
    let x : Aug K I := ⟨fun _ => 1,(constant_iff _).mpr (Or.inl div)⟩
    have e := h (((m.ker x).mpr (fun _ _ => rfl)).trans (map_zero F).symm)
    exact one_ne_zero (show (1 : K) = 0 from congrFun (congrArg Subtype.val e) i)
  intro h
  apply (injective_iff_map_eq_zero F).mpr
  intro x hx
  have c := (m.ker x).mp hx
  have e : x.val = fun _ => x.val i := funext fun j => c j i
  have z := ((constant_iff (p := p) (I := I) (x.val i)).mp (e ▸ x.property)).resolve_left h
  exact Subtype.ext (funext fun j => (c j i).trans z)

theorem fixed_pair (m : Model ρ F) (σ : Equiv.Perm I) (c : K)
    (h : ∀ x, F (permute σ x) = c • F x) {i j : I} (n : i ≠ j) :
    σ i = i ∨ σ i = j := by
  let A : Finset I := {i,j}
  have b := m.letters
  obtain ⟨l,hl,hs⟩ := Deleted.sparse A (by simp [A,n]; omega) σ
  simp only [A,mem_insert,mem_singleton,not_or] at hl hs
  let x := diff K i j
  have z : F (permute σ x - c • x) = 0 := by rw [map_sub,map_smul,h,sub_self]
  have e := (m.ker _).mp z (σ i) (σ l)
  change (permute σ x).val (σ i) - c * x.val (σ i) =
    (permute σ x).val (σ l) - c * x.val (σ l) at e
  by_contra u
  obtain ⟨a,d⟩ := not_or.mp u
  rw [permute_apply,permute_apply] at e
  unfold x at e
  rw [diff_hit n,diff_miss a d,diff_miss hl.1 hl.2,diff_miss hs.1 hs.2,
    mul_zero,sub_zero,sub_zero] at e
  exact one_ne_zero e

theorem projectively_faithful (m : Model ρ F) (σ : Equiv.Perm I) (c : K)
    (h : ∀ x, F (permute σ x) = c • F x) : σ = 1 := by
  ext i
  by_contra n
  change σ i ≠ i at n
  have b := m.letters
  obtain ⟨j,hj⟩ := outside ({σ i,i} : Finset I) (by simp [n]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hj
  exact hj.1 ((fixed_pair m σ c h (Ne.symm hj.2)).resolve_left n).symm

theorem scalar_trivial (m : Model ρ F) (g : G) (c : K) (h : ∀ x, ρ g x = c • x) :
    ρ g = 1 := by
  obtain ⟨σ,t⟩ := m.acts g
  have eq := projectively_faithful m σ c (fun x => (t x).trans (h _))
  subst σ
  apply AddEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := m.onto x
  exact (t x).symm

end QIso.Supplement.Deletion
