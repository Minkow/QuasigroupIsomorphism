import Quasigroup.FullGroup
import Quasigroup.MedianTransport
import Quasigroup.EnergyRename

/-! The entropy objective transports exactly when the marked set is carried by an additive bijection. A transported point in the sample retains the size of its coset class. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)

def sample (S : Finset X) (U : AddSubgroup X) :=
  label (fun x : S => x.val) U

def objective (S : Finset X) (U : AddSubgroup X) :=
  score (sample S U) (Nat.card U)

def rename (c : Energy.carries e.toEquiv S T) : ↥S ≃ ↥T := e.toEquiv.subtypeEquiv fun a => (c a).symm

include c in
theorem same_count (x : S) :
    Entropy.count (sample S U) x =
      Entropy.count (sample T (Median.transport e U)) (rename c x) := by
  apply card_equiv (rename c)
  intro y
  simp only [Entropy.block,mem_filter,mem_univ,true_and]
  change x.val-y.val ∈ U ↔ e x.val - e y.val ∈ U.map e.toAddMonoidHom
  rw [← map_sub,AddSubgroup.mem_map_equiv,AddEquiv.symm_apply_apply]

include c in
theorem same_mean :
    Entropy.mean (sample S U) = Entropy.mean (sample T (Median.transport e U)) := by
  rw [Entropy.mean,Entropy.mean,Fintype.card_congr (rename c)]
  congr 1
  apply Fintype.sum_equiv (rename c)
  intro x
  rw [same_count c U]

include c in
theorem same_score (live : S.Nonempty) :
    objective S U = objective T (Median.transport e U) := by
  letI : Nonempty S := nonempty_coe_sort.mpr live
  letI : Nonempty T := (rename c).symm.nonempty
  rw [objective,objective,score,score,uniform_entropy,uniform_entropy,same_mean c U,
    Fintype.card_congr (rename c),Median.size]

end QIso.Concentration

