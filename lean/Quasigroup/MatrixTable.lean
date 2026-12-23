import Quasigroup.MatrixInput

/-! The two permutation bases yield a projection table, which can then
be compressed once for all subsequent membership queries. -/
set_option autoImplicit false
namespace QIso.Mixed
open Short Sims
universe u v w r t
variable {G : Type u} [Group G] {C : Type w} [Group C]
    {x : Input G} {π : G →* C}

namespace Projection
variable (s : Projection x π)

def shorten : Projection x π where
  table := ⟨select x.member s.table.kernel,s.table.back⟩
  ok := ⟨(Short.generates x.test _).trans s.ok.kernel,s.ok.lift⟩

theorem short [Finite G] : 2^s.shorten.table.kernel.length ≤ Nat.card π.rangeRestrict.ker := by
  rw [←s.shorten.kernel]
  exact Short.short x.test _

theorem short_input [Finite G] :
    2^s.shorten.fiber.gens.length ≤ Nat.card π.rangeRestrict.ker := by
  rw [length]
  exact s.short

variable {X : Type v} {Y : Type r} [MulAction C X] [MulAction G Y]
    [DecidableEq X] [DecidableEq Y] [Finite X] [Finite Y]
    {U : List X} {V : List Y} {b : ℕ} (x : Input G) (π : G →* C)
    (size : Nat.card X + Nat.card Y ≤ b) (bc : Base (⊤ : Subgroup C) U)
    (bg : Base (⊤ : Subgroup G) V)

def byBases : Projection x π :=
  ⟨lifter π U V b x.gens,lifter_exact π U V size bc bg x.gens⟩

theorem cap : (byBases x π size bc bg).table.kernel.length ≤ (U.length+V.length)*b :=
  kernel_length _ _ _ _ _

theorem regular (K : Type*) [Group K] : Base (⊤ : Subgroup K) [(1:K)] := by
  intro g _ m
  simpa using m 1 (List.mem_singleton_self _)

open scoped Classical in
noncomputable def standard [Finite G] [Finite C] : Projection x π :=
  (byBases x π (le_refl _) (regular C) (regular G)).shorten

end Projection

end QIso.Mixed
