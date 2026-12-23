import Quasigroup.MatrixRecover

/-! Replace the matrix solver on an arbitrary source by a solver on
actual matrix subgroups, on their own sections of the original module. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

abbrev Tables (C : Type w) [Group C] :=
  ∀ (J : Type u) [Group J] [Finite J] (x : Input J) (π : J →* C), Projection x π

abbrev ImageSolver (C : Type w) [Group C] (M : Type v) [AddCommGroup M]
    [DistribMulAction C M] :=
  ∀ (H : Subgroup C) [Finite H], Input H →
    ∀ (X : Type v) [AddCommGroup X] [Finite X] [DistribMulAction H X], Section H M X →
      ∀ (P : Patch H X) (w : X), P.Solution w

def byImage [pr : Fact p.Prime] (k : ∀ x : M, p • x = 0)
    (tables : Tables.{u,w} C) (solve : ImageSolver C M) : MatrixSolver.{u,v,w} C M := by
  intro Y _ _ _ R J _ _ _ x π eq P w
  letI : Finite π.range := Finite.of_surjective _ π.rangeRestrict_surjective
  letI modp : Module (ZMod p) Y := AddCommGroup.zmodModule (killed R k)
  letI dimp : FiniteDimensional (ZMod p) Y := Module.Finite.of_finite
  letI := (projectedPatch eq P).act
  let s := tables J x π
  let r : (projectedPatch eq P).Output w :=
    solve π.range s.projected _ (finalSection eq P R)
      (projectedPatch eq P).descend ((QuotientAddGroup.mk' (transSpace eq P)) w)
  exact @Projection.restore J _ C _ Y _ _ _ π eq P x s p pr modp dimp w r

def fullTables (C : Type w) [Group C] [Finite C] : Tables.{u,w} C :=
  fun _ _ _ x π => Projection.standard x π

def bySubgroups [Fact p.Prime] [Finite C] (k : ∀ x : M, p • x = 0)
    (solve : ImageSolver C M) : MatrixSolver.{u,v,w} C M :=
  byImage k (fullTables C) solve

end QIso.Mixed
