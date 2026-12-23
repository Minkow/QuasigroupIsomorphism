import Quasigroup.SLRoots

/-! Cross-block roots contain every elementary transvection.
For two letters in one block, use a commutator through a letter
from another block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Standard
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
  {J : I → Type w} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {i j : I}

attribute [local instance] action

variable (p : ℕ) [Fact p.Prime] [CharP K p] [∀ i, Nonempty (J i)]

def slot (K : Type u) [Field K] (J : I → Type w) [∀ i, DecidableEq (J i)]
    (a : J i) (b : J j) (c : K) : Part K J j →ₗ[K] Part K J i :=
  (LinearMap.single K (fun _ : J i => K) a).comp (c • LinearMap.proj b)

theorem cross (a : J i) (b : J j) (h : i ≠ j)
    (n : (⟨i,a⟩ : Sigma J) ≠ ⟨j,b⟩) (c : K) :
    shear p h (slot K J a b c) = move K n c := by
  apply faith
  apply Units.ext
  apply DFunLike.ext
  intro v
  rw [rep_apply,rep_apply,shear_act,elementary]
  rfl

variable (other : ∀ i : I, ∃ j, j ≠ i) {H : Subgroup (GroupOf K J)}
    (has : ∀ i j (h : i ≠ j) X, shear p h X ∈ H)

include other has in
theorem elementary_in (r l : Sigma J) (h : r ≠ l) (c : K) : move K h c ∈ H := by
  obtain ⟨i,a⟩ := r
  obtain ⟨j,b⟩ := l
  by_cases n : i ≠ j
  · rw [←cross p a b n]
    exact has _ _ _ _
  obtain rfl := not_ne_iff.mp n
  obtain ⟨j,e⟩ := other i
  let t := Classical.arbitrary (J j)
  have ra : (⟨i,a⟩ : Sigma J) ≠ ⟨j,t⟩ := fun z => e.symm (congrArg Sigma.fst z)
  have rb : (⟨j,t⟩ : Sigma J) ≠ ⟨i,b⟩ := fun z => e (congrArg Sigma.fst z)
  have u := across h ra rb c (1:K)
  rw [mul_one] at u
  rw [←u,←cross p a t e.symm,←cross p t b e,commutatorElement_def]
  exact H.mul_mem (H.mul_mem (H.mul_mem (has _ _ _ _) (has _ _ _ _))
    (H.inv_mem (has _ _ _ _))) (H.inv_mem (has _ _ _ _))

def roots (K : Type u) [Field K] [CharP K p] (J : I → Type w) [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] [∀ i, Nonempty (J i)] (other : ∀ i : I, ∃ j, j ≠ i) :
    Roots K (Part K J) (GroupOf K J) where
  faithful := faith
  root _ _ h X := shear p h X
  act _ _ h X := shear_act X p h
  gen _ q := generated (elementary_in p other q)

end QIso.BlockTest.Standard
