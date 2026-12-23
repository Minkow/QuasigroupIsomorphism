import Quasigroup.MatrixWords
import Quasigroup.MixedTheorem

/-! A flag by sections of sums of short words supplies all matrix calls
in the mixed algorithm. Only the two-slot frontier remains parameterized. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n : ℕ}

open scoped TensorProduct
open Module
attribute [local instance] Tensor.diagonal
variable {p m k : ℕ} [Fact p.Prime]

structure TensorFlag (p m : ℕ) [Fact p.Prime] (C : Type w) [Group C]
    (M : Type v) [AddCommGroup M] [DistribMulAction C M] (n : ℕ) where
  F : ℕ → AddSubgroup M
  stable : ∀ j, InvariantUnder C (F j)
  down : ∀ j, F (j+1) ≤ F j
  top : F 0 = ⊤
  bot : F n = ⊥
  words : ∀ j, j < n → letI := Section.layerAct (stable (j+1)) (stable j)
    WordSum p m C (Section.Layer (F (j+1)) (F j))

namespace TensorFlag
variable (L : TensorFlag p m C M n) (pick : Problem.Choose.{w,v,v} p m k)
    (finish : Problem.Terminal pick) (tables : Tables.{u,w} C)

def series : Series C M n :=
  ⟨L.F,L.stable,L.down,L.top,L.bot,fun j t =>
    letI := Section.layerAct (L.stable (j+1)) (L.stable j)
    (L.words j t).embedded pick finish⟩

variable {D : Type r} [Group D] [Finite D] [IsSolvable D]
    [Finite M] [DistribMulAction D M] {N : ℕ} (h : Actions C D M p N)

def program : Program.{u,v,w,r} C D M N :=
  mixed h ((L.series pick finish).matrix h.killed tables)

variable {G : Type u} [Group G] [Finite G] [DistribMulAction G M]
    (x : Input G) (f : Maps G C D M) (P : Patch G M) (y : M)

theorem result :
    let out := L.program pick finish tables h G x f P y
    out.calls ≤ budget N (width M) ∧
    ∀ g, P.error g = y ↔ out.reply.val.denotes g :=
  ⟨(L.program pick finish tables h G x f P y).within,
    (L.program pick finish tables h G x f P y).reply.property⟩

def reference [Finite C] : Program.{u,v,w,r} C D M N :=
  let first := Problem.firstOnly.{w,v,v} p m (20*m)
  L.program first (Problem.fallback first) (fullTables C) h

theorem reference_iff [Finite C] (g : G) :
    P.error g = y ↔ (L.reference h G x f P y).reply.val.denotes g :=
  (L.reference h G x f P y).reply.property g

end TensorFlag

end QIso.Mixed
