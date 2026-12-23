import Quasigroup.UnaryKernel
import Quasigroup.FineModel
import Quasigroup.SplitReserve
import Quasigroup.LocalBound

/-! Actual data and invariants at entry to the row solver. The same
original base and the same initial coordinate limits are used at
every node. A call can precede the projection tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a : ℕ} {b : V.Names → ℝ}

structure Call (V : Family P) (a : ℕ) (b : V.Names → ℝ) (O : Type u) [Group O] where
  K : V.Names → Type u
  [kg : ∀ i, Group (K i)]
  [kf : ∀ i, Finite (K i)]
  [old : Subsingleton (K V.zero)]
  A : V.Groups a K
  keep : Maintains A
  G : Type u
  H : Type u
  [gg : Group G]
  [hg : Group H]
  [gf : Finite G]
  [hf : Finite H]
  σ : G →* O
  proj : H →* G
  D : Extension K proj
  B : Extension.Tests proj (V.Strip a)
  moves : D.Respects
  localRows : Local D B A
  bound : Funded V b σ.ker (stock K)
  enough : 3 ≤ a

attribute [instance] Call.kg Call.kf Call.old Call.gg Call.hg Call.gf Call.hf

namespace Call
variable (C : Call V a b O)

abbrev Ready := Model C.D C.B C.A
abbrev activeSize := size C.K
def ok (g : C.H) := ∀ j, C.B.ok g j

theorem costs {l : ℕ} {c : ℝ} (cap : ∀ i, b i ≤ c*l)
    (ub : Fintype.card α ≤ 2^l) (pos : 0 ≤ c) :
    bits C.σ.ker ≤ c*l^2 ∧ xi C.σ.ker ≤ 2*(c*l) :=
  ⟨C.bound.log_order cap ub pos,C.bound.xi_bound cap⟩

theorem finish (m : C.Ready) :
    Funded V b (after C.σ C.proj C.B.source) 0 :=
  C.bound.completed C.keep C.enough m.true_kernel

theorem empty_before (e : ¬ C.B.projected.Nonempty) : ¬∃ g, C.ok g :=
  fun ⟨g,h⟩ => e ⟨g,C.B.necessary g h⟩

theorem empty_unary (e : ¬ (C.D.unaryTest C.B).Nonempty) : ¬∃ g, C.ok g :=
  fun ⟨g,h⟩ => e ⟨g,C.D.unary_contains C.B g h⟩

end Call
end QIso.Glue.Family
