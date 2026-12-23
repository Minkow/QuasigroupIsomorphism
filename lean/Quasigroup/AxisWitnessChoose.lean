import Quasigroup.AxisWitnessNormal

/-! Choose one supported element of order dividing a prime at most five, coprime both to the radical prime and to the coefficient prime. Store its precise projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisWitness
open Subgroup Separation Cross Matrix BlockTest SliceLift
universe u v w
variable {G H W : Type u} [Group G] [Group H] [Group W] {p l q a : ℕ}
    [Fact p.Prime] [Fact l.Prime] {N : Type w} [Fintype N] [DecidableEq N]
    {K : Type v} [Field K] [CharP K l] (f : H →* G)
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 12400
set_option synthInstance.maxHeartbeats 190000

variable [Finite H] [Finite W] (π : H →* W) (sur : Function.Surjective π)
    (pg : IsPGroup l π.ker) (pf : Perfect (⊤ : Subgroup H))
    (F : SpecialLinearGroup N K →* W) (gen : GeneratesNormally F)
    (ne : p ≠ l) (bound : a^8 < 2^(Fintype.card N - 2))

structure Mark (f : H →* G) (π : H →* W) (F : SpecialLinearGroup N K →* W)
    (p l a : ℕ) where
  probe : Probe f p a
  q : ℕ
  prime : q.Prime
  small : q ≤ 5
  tame : l.Coprime q
  useful : p.Coprime q
  D : SmallCycle q
  sites : Fin 5 ↪ N
  at_axis : π probe.x = F (D.test K sites)
  per : probe.x ^ q = 1

include sur pg pf gen ne bound in
theorem choose (room : 6 ≤ Fintype.card N) : Nonempty (Mark f π F p l a) := by
  haveI := pg.isNilpotent
  obtain ⟨q,t,u,g,k,⟨D⟩⟩ := choose_cycle (Fact.out : l.Prime) (Fact.out : p.Prime)
  obtain ⟨j⟩ : Nonempty (Option (Fin 5) ↪ N) :=
    Function.Embedding.nonempty_of_card_le (by simpa using room)
  let i : Fin 5 ↪ N := ⟨fun x => j (some x),fun _ _ e => Option.some.inj (j.injective e)⟩
  have spare : j none ∉ Set.range i := by
    rintro ⟨b,e⟩
    exact Option.noConfusion (j.injective e)
  let y := F (D.test K i)
  obtain ⟨z⟩ := lift_family π sur pg (s := fun _ : Unit => y) (fun _ _ => Commute.refl _)
    g (fun _ => by unfold y; rw [←map_pow,D.per K i,map_one])
  let x := z.t ()
  have lift : π x = F (D.test K i) := z.change ()
  have per : x ^ q = 1 := z.per ()
  refine ⟨⟨⟨x,SliceLift.every f π sur pg pf F gen ne bound x,?_⟩,q,u,t,g,k,D,i,lift,per⟩⟩
  intro M _ tor ρ test
  have kill := repeat_kill ρ (f x) (q := q) (by rw [←map_pow,per,map_one]) k.symm tor test
  exact force π sur pf F gen (D.inside K i) (D.ne K i) spare lift (ρ.comp f) kill

end QIso.AxisWitness

