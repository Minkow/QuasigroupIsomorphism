import Quasigroup.CrossCriterion
import Quasigroup.SmallScreen

/-! A single nine-letter criterion simultaneously detects the whole local action on prime modules and passes every small-coefficient screen, even on higher prime powers. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Separation Cross Subgroup
universe u v w
variable {G H W : Type u} [Group G] [Group H] [Group W] {p l a : ℕ}
    [Fact p.Prime] [Fact l.Prime] {N : Type w} [Fintype N] [DecidableEq N]
    {K : Type v} [Field K] [CharP K l] (f : H →* G)
set_option maxHeartbeats 1120000
structure Foreign (f : H →* G) (p a : ℕ) where
  t : Fin 9 → H
  detects : Criterion t p
  valid : ∀ v : Fin 3 → Fin 9, Screen.{u,u} (f ∘ t ∘ v) p a

theorem foreign [Finite H] [Finite W] (π : H →* W) (sur : Function.Surjective π)
    (pg : IsPGroup l π.ker) (pf : Perfect (⊤ : Subgroup H))
    (F : Matrix.SpecialLinearGroup N K →* W)
    (gen : GeneratesNormally F) (ne : p ≠ l)
    (room : 46 ≤ Fintype.card N) (bound : a^8 < 2^(Fintype.card N - 2)) :
    Nonempty (Foreign f p a) := by
  haveI := pg.isNilpotent
  obtain ⟨q,k,r,c,_,⟨D⟩⟩ := choose_cycle (Fact.out : l.Prime) (Fact.out : p.Prime)
  obtain ⟨s,B,o,Y,per⟩ := SmallCycle.nine K room D
  have comm (i j) : Commute ((F ∘ s) i) ((F ∘ s) j) := (Y.pairwise i j).map F
  obtain ⟨d⟩ := lift_family π sur pg comm c (fun i => by
    rw [Function.comp_apply,←map_pow,per,map_one])
  refine ⟨⟨d.t,⟨d.commute,d.small r.pos k,?_⟩,?_⟩⟩
  · intro M _ tor ρ h
    exact cross_triple Y gen ((Nat.coprime_primes Fact.out Fact.out).mpr ne.symm) π sur pf
      d.t d.change d.commute tor ρ h
  intro v
  exact Screen.other f π sur pg F gen ne (by omega) bound (d.t (v 0)) c (d.per _) rfl

end QIso.SliceLift

