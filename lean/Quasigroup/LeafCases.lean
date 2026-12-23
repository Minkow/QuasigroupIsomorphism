import Quasigroup.LeafReduction
import Quasigroup.FixedRounds
import Quasigroup.ModelChart
import Quasigroup.FibreLinearSolve
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Terminal reductions to a linear quotient target or to the
projected pair relations at a predetermined round. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a : ℕ} {b : V.Names → ℝ}

namespace Call
variable (C : Call V a b O)

open Module Gluing
variable {p : ℕ} [Fact p.Prime] (m : C.Ready)

def basisSet {k E : Type*} [Field k] [AddCommGroup E] [Module k E] (L : Submodule k E) : Set E :=
  L.subtype '' Set.range (Basis.ofVectorSpace k L)

theorem spans {k E : Type*} [Field k] [AddCommGroup E] [Module k E] (L : Submodule k E) :
    Submodule.span k (basisSet L) = L := by
  rw [basisSet,← Submodule.map_span,Basis.span_eq,Submodule.map_subtype_top]

def additive (c : Chart p C.K) : C.Reduction where
  points := {b | ∃ g, C.proj g = b ∧
    (Laws.Image (c.equations C.A)).mkQ ((m.laws c).err g) =
    (Laws.Image (c.equations C.A)).mkQ (m.compare c).target}
  shifts := (C.D.linear c).shift '' {x | x ∈ FibreLinear.directions (c.equations C.A)}
  image := by
    ext g
    constructor
    · rintro ⟨h,rfl,e⟩
      obtain ⟨x,a,d⟩ := ((m.compare c).fiber h).mpr e
      exact ⟨x,a,(C.B.all_iff x).mp d⟩
    rintro ⟨x,rfl,d⟩
    exact ⟨x,rfl,((m.compare c).fiber x).mp ⟨x,rfl,(C.B.all_iff _).mpr d⟩⟩
  kernel := ((m.laws c).shift_generators _ (FibreLinear.spans _)).trans (by rw [m.same_source])

def simple (full : C.A.Full) (F : SimpleBuild C.K) : C.Reduction where
  points := F.projection C.D C.B (F.rounds C.H)
  shifts := F.changes full C.D
  image := F.at_limit full m le_rfl
  kernel := F.exact_changes full m

def terminal (m : C.Ready) (full : C.A.Full) (leaf : entire C.K) : C.Reduction :=
  if hp : prime C.K = 0 then C.simple m full (SimpleBuild.of_leaf leaf hp)
  else
    letI : Fact (prime C.K).Prime := ⟨(vector leaf hp).1⟩
    C.additive m (Chart.ofLeaf leaf hp)

theorem trivial (m : C.Ready) (done : C.activeSize = 1) (g : C.H) : C.ok g := by
  haveI := (Nat.card_eq_one_iff_unique.mp done).1
  intro j
  obtain ⟨x,hx⟩ := m.perRow g j
  rwa [Subsingleton.elim x 1,map_one,mul_one] at hx

end Call
end QIso.Glue.Family
