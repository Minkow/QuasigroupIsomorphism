import Quasigroup.AxisLetterCycle
import Quasigroup.AxisWitnessSolve

/-! A marked foreign probe has a coprime lift and a planted prime-field block. Use its actual distinguished element, including on the diagonal triple. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisLetter
open Matrix AxisFrame Cross
universe u v w
variable {I N J : Type} [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    [Fintype J] [DecidableEq J] {K : Type v} [Field K]
    {l q p m a b r : ℕ} [Fact l.Prime] [CharP K l]
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 16800
set_option synthInstance.maxHeartbeats 220000

open AxisWitness AxisPlace AxisHold AxisScreen
variable {n δ b₀ : ℕ} {G H W : Type u} [Group G] [Group H] [Group W]
    [Finite G] [Finite H] [Finite W] (f : H →* G) (π : H →* W)
    (F : SpecialLinearGroup N K →* W) [Fact p.Prime]

theorem same_power (x : @SpecialLinearGroup N _ _ (ZMod l) (Field.toCommRing))
    (e : x^q = 1) : (show SpecialLinearGroup N (ZMod l) from x)^q = 1 := by
  exact e

theorem cycle_model (K : Type v) [Field K] [CharP K l] (D : SmallCycle q)
    (e : Fin 5 ↪ N) (i : Fin 5 ↪ J) (room : Fintype.card J ≤ Fintype.card N) :
    ∃ (m : SpecialLinearGroup J (ZMod l) →* SpecialLinearGroup N K)
      (w : SpecialLinearGroup (Fin 5) (ZMod l)), w^q = 1 ∧
      m ((coord (ZMod l) i).push w) = D.test K e := by
  obtain ⟨m,hm⟩ := fit_cycle K D (l := l) e i room
  refine ⟨m,cycle D l,?_,hm⟩
  exact same_power (l := l) (cycle D l) (D.per (ZMod l) (Function.Embedding.refl (Fin 5)))

theorem marked (sur : Function.Surjective π) (pg : IsPGroup l π.ker)
    (z : Mark f π F p l a) (ne : p ≠ l)
    (many : n ≤ Fintype.card N) (amp : Ample n l δ r b₀)
    (room : Room δ a r) (fitK : 6*δ ≤ 12*b₀*r) :
    Covered (SliceLift.diagonal (f z.probe.x)) p δ a (10812*b₀) := by
  haveI : Fact z.q.Prime := ⟨z.prime⟩
  obtain ⟨j⟩ : Nonempty (Fin 5 ↪ Fin n) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin,Fintype.card_fin]; have := amp.space; have := amp.copies; omega)
  obtain ⟨m,w,per,eq⟩ := cycle_model K z.D (l := l) z.sites j (by rwa [Fintype.card_fin])
  let L : Lane (Fin n) (Fin 5) W l z.q :=
    ⟨F.comp m,coord (ZMod l) j,w,per⟩
  let x := SliceLift.diagonal z.probe.x
  have common : AxisOrbit.Common x z.q := ⟨fun _ _ => Commute.refl _,fun _ => z.per⟩
  have atL : ∀ i, π (x i) = L.letter :=
    fun _ => z.at_axis.trans (congrArg F eq.symm)
  exact (different π sur pg z.tame.symm common (by rwa [Fintype.card_fin]) (by simp)
    room fitK ne L atL).map f

end QIso.AxisLetter

