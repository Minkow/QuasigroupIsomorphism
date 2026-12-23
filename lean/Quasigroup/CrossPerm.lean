import Quasigroup.CrossFive
import Quasigroup.CrossBlocks

/-! Realize the chosen test by permutation matrices. A single
injection of 46 labels supplies nine disjoint blocks and one spare coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

open Matrix BlockTest
variable {N : Type w} [Fintype N] [DecidableEq N] {K : Type*} [Field K]
    {i j k t : N}

local notation "SL" => SpecialLinearGroup N K
variable {o v r : N} {S T : Set N} {g h : SpecialLinearGroup N K}

open Equiv
variable {q : ℕ}

namespace SmallCycle
variable (D : SmallCycle q) (ι : Fin 5 ↪ N) (K)

def test : SpecialLinearGroup N K :=
  ⟨(1 : Matrix N N K).submatrix (D.perm ι) id,by
    rw [det_permute,D.plus]; simp⟩

theorem power (n : ℕ) :
    ((D.test K ι)^n).val = (1 : Matrix N N K).submatrix (D.perm ι ^ n) id := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',SpecialLinearGroup.coe_mul,ih]
    change (1 : Matrix N N K).submatrix (D.perm ι) (Equiv.refl _) * _ = _
    rw [one_submatrix_mul,submatrix_submatrix,pow_succ]
    rfl

theorem per : D.test K ι ^ q = 1 := by
  apply Subtype.ext
  rw [D.power K ι q,D.order]
  rfl

theorem ne : D.test K ι ≠ 1 := by
  intro e
  have f : (1 : Matrix N N K) (D.perm ι (ι 0)) (ι 0) =
      (1 : Matrix N N K) (ι 0) (ι 0) :=
    congrArg (fun A : SpecialLinearGroup N K => A.val (ι 0) (ι 0)) e
  rw [one_apply_ne (D.nontrivial ι),one_apply_eq] at f
  exact zero_ne_one f

theorem inside : Inside (Set.range ι) (D.test K ι) := by
  intro a b h
  change (1 : Matrix N N K) (D.perm ι a) b - (1 : Matrix N N K) a b ≠ 0 at h
  constructor
  · by_contra e
    exact h (sub_eq_zero.mpr (by rw [D.fixes ι e]))
  by_contra e
  have t := D.fixes ι e
  by_cases b' : a = b
  · subst a; exact h (sub_eq_zero.mpr (by rw [t]))
  have f : D.perm ι a ≠ b := fun r => b' ((D.perm ι).injective (r.trans t.symm))
  exact h (by rw [one_apply_ne f,one_apply_ne b',sub_self])

theorem nine (room : 46 ≤ Fintype.card N) (D : SmallCycle q) :
    ∃ (s : Fin 9 → SpecialLinearGroup N K) (B : Fin 9 → Set N) (o : N),
      DisjointTests s B o ∧ ∀ i, s i ^ q = 1 := by
  obtain ⟨j⟩ : Nonempty (Option (Fin 9 × Fin 5) ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using room)
  let u : Fin 9 → (Fin 5 ↪ N) := fun i =>
    ⟨fun x => j (some (i,x)),fun _ _ e => (Prod.mk.inj (Option.some.inj (j.injective e))).2⟩
  refine ⟨fun i => D.test K (u i),fun i => Set.range (u i),j none,
    ⟨fun _ => D.inside K _,?_,fun _ => D.ne K _,?_⟩,fun _ => D.per K _⟩
  · rintro i ⟨x,e⟩
    exact Option.noConfusion (j.injective e)
  intro i k n
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,e⟩
  exact n (Prod.mk.inj (Option.some.inj (j.injective e.symm))).1

end SmallCycle

end QIso.Cross
