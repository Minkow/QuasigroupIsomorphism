import Quasigroup.RowScanGate
import Quasigroup.RowScanThrough

/-! Freeze the selected row tests in a dependent list. This builds a reader once per retained representative, outside the traversal. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    {p d l c : ℕ} [Fact p.Prime] (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 870000
open FlagScan
variable (A : ∀ i, Deck (F.Q i).X) (L : List (Source F l))
    (gen : groupOf L = ⊤)
variable {G : Type u} [Group G] (π : G →* W) (B : Builder F l)

abbrev Tests (l : ℕ) := List (Σ i, Gate (Row F l i))

@[noinline] def collect (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (gen : groupOf L = ⊤) (J : List I) : Tests F l :=
  J.map fun i => ⟨i,gate F A L B vol room law gen i⟩

def accept (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (T : Tests F l)
    (x : (Family.large W p l).comap π) :=
  T.all fun t => t.snd.test (through F π vol room law t.fst x)

include vol room law gen

theorem collected [DecidableEq I] (J : List I) (x : (Family.large W p l).comap π) :
    accept F π vol room law (collect F A L B vol room law gen J) x = true ↔
      ∀ j : J.toFinset, (gate F A L B vol room law gen j.val).test
        (through F π vol room law j.val x) = true := by
  simp only [accept,collect,List.all_map,List.all_eq_true,Function.comp_apply]
  exact ⟨fun h j => h _ (List.mem_toFinset.mp j.property),
    fun h i hi => h ⟨i,List.mem_toFinset.mpr hi⟩⟩

end QIso.RowScan

