import Quasigroup.FlagFrameSurjective
import Quasigroup.FlagFrameVolume

/-! The first drop subgroup is exactly the kernel of the full product projection. This supplies both group-theoretic hypotheses of the shear reduction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}
namespace Atlas
variable (F : Atlas A)
variable [Fintype I]

open FlagShear Shifts

def filtered : Filtration A F.stabilizer.subtype (FlagBudget.height F.record) where
  cut i j := (edge ⊥ (F i).entries j).toAddSubgroup
  mono i := monotone_nat_of_le_succ fun j _ m => (F i).valid.rise j m
  start _ := by rw [edge]; rfl
  full i := by rw [(F i).valid.final (F.row_length i)]; rfl
  stable g i j _ m := preserves_edge (F := F i) (g.property i) j m
  faithful := F.stabilizer.subtype_injective

theorem first : F.diagonal.ker = F.filtered.level 1 := by
  ext g
  rw [F.kernel]
  change _ ↔ ∀ i, Drops (g.val i) ⊥ (F i).entries
  exact forall_congr' fun i => ((F i).valid.drops (fun _ _ => Submodule.mem_top)).symm

theorem descend (sq : Squarefree n) (multiple : ∀ i, (A i).p ∣ n) (b : Board F.stabilizer)
    (bound : extent n b ≤ 2^d) :
    ∃ q : EndStage b F.diagonal n (Nat.clog 2 (FlagBudget.height F.record)),
      q.route.last.degree+1 ≤ 2^(d*(2*(FlagBudget.height F.record+1))^3) :=
  F.filtered.finish sq multiple b F.onto F.first bound

theorem bound {W : ℕ} {η : ℝ} (primes : ∀ i, (A i).p ≤ 2^W)
    (multiple : ∀ i, (A i).p ∣ n) (base : Nat.card (Tuple A) ≤ 2^d)
    (h : FlagBudget.Normal (η*d) F.record) : Wiring.Bound F.block W d n η := by
  intro j
  refine ⟨primes j.1,multiple j.1,?_,?_⟩
  · rw [mul_assoc,← Real.le_logb_iff_rpow_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)]
    exact F.big h j
  have e : Function.Surjective (Function.eval j : Tuple F.block → (F.block j).V) :=
    fun x => ⟨Pi.single j x,Pi.single_eq_same _ _⟩
  exact (Nat.card_le_card_of_surjective _ e).trans (F.volume.trans base)

end Atlas

end QIso.FlagFrame

