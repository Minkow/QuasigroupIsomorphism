import Quasigroup.CutCompare
import Quasigroup.ShortList

/-! The selection rule reads only the given generators, the generators for each kernel, and equality in the matrix images. Commutation is checked on generators of both subgroups. -/
set_option autoImplicit false
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))

open Short
variable (L : List G) (K : I → List G)

def dead [∀ i, DecidableEq (X i)] (i : I) :=
  L.all fun g => decide (π i g = 1)

def test [∀ i, DecidableEq (X i)] (i j : I) :=
  (K j).all fun x => L.all fun g => decide (π i g * π i x = π i x * π i g)

variable (gen : groupOf L = ⊤) (ker : ∀ i, groupOf (K i) = (π i).ker)

theorem on_list {S : List G} {P : Subgroup G} : groupOf S ≤ P ↔ ∀ g ∈ S, g ∈ P :=
  Subgroup.closure_le _

include gen onto

theorem scalar_list (i : I) (x : G) :
    x ∈ scalar π i ↔ ∀ g ∈ L, π i g * π i x = π i x * π i g := by
  rw [commuting π onto]
  refine ⟨fun h g _ => h g,fun h g => ?_⟩
  let C := (centralizer ({π i x} : Set (X i))).comap (π i)
  have u : groupOf L ≤ C := by
    apply on_list.mpr
    intro y hy
    apply mem_centralizer_iff.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact (h _ hy).symm
  rw [gen] at u
  exact (mem_centralizer_iff.mp (u (mem_top g)) (π i x) rfl).symm

variable [∀ i, DecidableEq (X i)]
include q

theorem dead_iff (i : I) : dead π L i = true ↔ scalar π i = ⊤ := by
  simp only [dead,List.all_eq_true,decide_eq_true_eq,killed π q onto]
  rw [eq_top_iff,←gen,on_list]
  simp only [MonoidHom.mem_ker]

include ker in
theorem test_iff {i : I} (a : scalar π i ≠ ⊤) (j : I) :
    test π L K i j = true ↔ scalar π i = scalar π j := by
  rw [compare π q onto a,←ker,on_list]
  simp only [test,List.all_eq_true,decide_eq_true_eq,scalar_list π onto L gen]

end QIso.Cut

