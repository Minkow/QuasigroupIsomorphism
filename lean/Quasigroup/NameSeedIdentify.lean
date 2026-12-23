import Quasigroup.NameRoundsSolve

/-! To start a comparison it suffices to test cardinality and annihilation of the target by the source prime. This includes dimension zero, where primes need not agree. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000

variable (v : Axis.{u}) (W : Type u) [AddCommGroup W] [Finite W]

def test := Nat.card v.V = Nat.card W ∧ ∀ x : W, v.p • x = 0

omit [Finite W] in
theorem necessary (g : v.V ≃+ W) : test v W := by
  refine ⟨Nat.card_congr g.toEquiv,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := g.surjective y
  rw [← map_nsmul,v.exponent,map_zero]

def identify (h : test v W) : v.V ≃+ W := by
  let a : Axis.{u} := ⟨W,v.p,v.prime,h.2⟩
  have d : v.dim = a.dim :=
    Nat.pow_right_injective v.prime.one_lt (v.size.symm.trans (h.1.trans a.size))
  letI : Module (ZMod v.p) a.V := a.instModuleZModPV
  letI : Module.Finite (ZMod v.p) a.V := Module.Finite.of_finite
  exact (LinearEquiv.ofFinrankEq (R := ZMod v.p) v.V a.V d).toAddEquiv

def valid [Fintype W] :=
  decide (Nat.card v.V = Nat.card W) &&
    (Finset.univ : Finset W).toList.all (fun x => decide (v.p • x = 0))

omit [Finite W] in
theorem valid_iff [Fintype W] : valid v W = true ↔ test v W := by
  simp [valid,test]

end QIso.NameSeed

