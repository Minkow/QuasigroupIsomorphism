import Quasigroup.IsolationResult

/-! Regroup the retained coordinates by characteristic for the lifting argument and flatten them for the cover argument. The kernel does not change. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type u} {J : I → Type u} {C : ∀ i, J i → Type u}
    [∀ i j, Group (C i j)] (B : ∀ i, Projection G (∀ j, C i j))

abbrev entry (C : ∀ i, J i → Type u) (k : Sigma J) := C k.1 k.2

def flat : joint B →* ∀ k : Sigma J, C k.1 k.2 where
  toFun x k := combined B x k.1 k.2
  map_one' := by funext k; rw [map_one]; rfl
  map_mul' x y := by funext k; rw [map_mul]; rfl

theorem flat_sur (h : Function.Surjective (combined B)) :
    Function.Surjective (flat B) := by
  intro y
  obtain ⟨x,e⟩ := h (fun i j => y ⟨i,j⟩)
  exact ⟨x,funext fun k => congrFun (congrFun e k.1) k.2⟩

theorem flat_kernel : (flat B).ker = (combined B).ker := by
  ext x
  constructor
  · intro m
    apply MonoidHom.mem_ker.mpr
    exact funext fun i => funext fun j => congrFun (show flat B x = 1 from m) ⟨i,j⟩
  intro m
  apply MonoidHom.mem_ker.mpr
  exact funext fun k => congrFun (congrFun (show combined B x = 1 from m) k.1) k.2

variable [Fintype I]

theorem flat_soluble (h : Result B) : IsSolvable (flat B).ker := by
  rw [flat_kernel]
  exact h.solvable

end QIso.Isolation

