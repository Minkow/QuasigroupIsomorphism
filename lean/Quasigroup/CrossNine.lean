import Quasigroup.CrossBlocks
import Quasigroup.CrossLinearGap

/-! The triple-difference test on a perfect extension. No
semisimplicity hypothesis on the module or the lifted action is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

open Matrix BlockTest
variable {N : Type w} [Fintype N] [DecidableEq N] {K : Type*} [Field K]
    {i j k t : N}

local notation "SL" => SpecialLinearGroup N K
variable {o v r : N} {S T : Set N} {g h : SpecialLinearGroup N K}

variable {s : Fin 9 → SpecialLinearGroup N K} {B : Fin 9 → Set N}
variable {W : Type u} [Group W] [CharP K p] {f : SpecialLinearGroup N K →* W}

theorem Kills.pull {I : Type*} {D : Type*} [Group D] (j : D →* W) {t : I → D}
    {ρ : Rep W M} {n : ℕ} (z : Kills ρ (j ∘ t) n) : Kills (ρ.comp j) t n :=
  fun L d u => z L d u

theorem DisjointTests.detect (D : DisjointTests s B o) (gen : GeneratesNormally f)
    (cop : Nat.Coprime p l) : Detect (f ∘ s) l 9 := by
  intro Y _ tor ρ z
  obtain ⟨v,r,q,d,e,h⟩ := D.common 0
  have k := normal_move q d e (h.nine cop tor (period q 1) (z.pull f))
  apply gen _ inferInstance
  rintro _ ⟨g,rfl⟩
  exact (show g ∈ (ρ.comp f).ker by rw [k]; trivial)

theorem cross_triple (D : DisjointTests s B o) (gen : GeneratesNormally f)
    (cop : Nat.Coprime p l) (π : G →* W) (sur : Function.Surjective π)
    [Group.IsNilpotent π.ker] (pf : Perfect (⊤ : Subgroup G))
    (t : Fin 9 → G) (e : ∀ i, π (t i) = f (s i)) (c : ∀ i j, Commute (t i) (t j))
    (tor : ∀ v : M, l • v = 0) (ρ : Rep G M) (h : Triple ρ t) : ρ.ker = ⊤ :=
  Detect.lifted (t := f ∘ s) sur e (D.detect gen cop) c pf tor h

end QIso.Cross
