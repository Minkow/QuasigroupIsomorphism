import Quasigroup.KernelMotion

/-! Only one orbit of kernels is needed. Its sum may already give
a proper invariant subspace before all blocks have been considered. -/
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

def Intertwines (ρ : Rep G M) (f : End M) := ∀ g : G, Commute (act ρ g) f

def Preserved (ρ : Rep G M) (U : AddSubgroup M) :=
  ∀ f : End M, Intertwines ρ f → ∀ x ∈ U, f x ∈ U

def Family (ρ : Rep G M) (U : AddSubgroup M) :=
  {W : AddSubgroup M // ∃ g, move ρ g U = W}

namespace Family

def first (ρ : Rep G M) (U : AddSubgroup M) : Family ρ U := ⟨_,1,move_one ρ U⟩

instance : Nonempty (Family ρ U) := ⟨first _ _⟩
instance [Finite M] : Finite (Family ρ U) := by unfold Family; infer_instance

instance : MulAction G (Family ρ U) where
  smul g W := ⟨move ρ g W.val, by
    obtain ⟨t,e⟩ := W.property
    exact ⟨g*t,by rw [move_mul,e]⟩⟩
  one_smul _ := Subtype.ext (move_one ..)
  mul_smul g h _ := Subtype.ext (move_mul ..)

def slot (i : Family ρ U) := i.val

theorem place (g : G) (i : Family ρ U) : slot (g • i) = move ρ g (slot i) := rfl

theorem reach (i : Family ρ U) : ∃ g : G, g • first ρ U = i := by
  obtain ⟨g,e⟩ := i.property
  exact ⟨g,Subtype.ext e⟩

variable (a : Atom D U) (ok : Normalizes ρ D)
  (all : ∀ f, Intertwines ρ f → Central D f)

include a ok in
theorem good (i : Family ρ U) : Atom D (slot i) := by
  obtain ⟨g,rfl⟩ := reach i
  exact a.move ok g

include a ok all in
theorem block (i : Family ρ U) : Preserved ρ (slot i) :=
  fun f h _ m => (good a ok i).closed.preserves (all f h) m

variable [Fintype (Family ρ U)]

theorem stable : Stable ρ (total (slot (ρ := ρ) (U := U))).range := by
  rintro g _ ⟨x,rfl⟩
  change act ρ g (∑ i, (x i).val) ∈ _
  rw [map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  exact within_total (g • i) (moved ρ g (x i).property)

include a ok all in
theorem preserved : Preserved ρ (total (slot (ρ := ρ) (U := U))).range := by
  rintro f h _ ⟨x,rfl⟩
  change f (∑ i, (x i).val) ∈ _
  rw [map_sum]
  apply AddSubgroup.sum_mem
  intro i _
  exact within_total i (block a ok all i f h _ (x i).property)

end Family

end QIso.Soluble.Linear
