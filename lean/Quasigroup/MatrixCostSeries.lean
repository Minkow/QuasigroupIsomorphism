import Quasigroup.MatrixCostEmbedded

/-! A single traversal replays the quotient flag, charging only factors reached by the original call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Gluing.Calls Tensor Mixed CallCost
attribute [local instance] Tensor.diagonal
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n b c : ℕ}
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 139000
set_option synthInstance.maxSize 9500

variable (L : Series C M n)

def Grid (L : Series C M n) (b : ℕ) :=
  ∀ j (k : j < n),
    letI := Section.layerAct (L.stable (j+1)) (L.stable j)
    Meter (L.solve j k) b

variable (g : Grid L b) [Finite J] [Finite Y] (x : Input J) (inj : Function.Injective π)
    (R : Within π M Y) (P : Patch J Y) (w : Y)

def onLayer (j : ℕ) (k : j < n) :
    letI := DistribMulAction.compHom M π
    letI := Section.layerAct (R.image_stable (embeddingStable π (L.stable (j+1))))
      (R.image_stable (embeddingStable π (L.stable j)))
    Task J (Section.Layer (R.image (L.F (j+1))) (R.image (L.F j))) b := by
  letI := DistribMulAction.compHom M π
  letI := Section.layerAct (L.stable (j+1)) (L.stable j)
  letI := Section.layerAct (R.image_stable (embeddingStable π (L.stable (j+1))))
    (R.image_stable (embeddingStable π (L.stable j)))
  exact (g j k).factor x inj (factorSection R _ _ (L.down j))

theorem onLayer_eq :
    letI := DistribMulAction.compHom M π
    let F := fun j => R.image (L.F j)
    let a := fun j => R.image_stable (embeddingStable π (L.stable j))
    plain F a (onLayer L g x inj R) =
      fun j k => factorSolver R _ _ (L.down j) x inj (L.solve j k) := by
  letI := DistribMulAction.compHom M π
  intro F a
  funext j k
  letI := Section.layerAct (L.stable (j+1)) (L.stable j)
  letI := Section.layerAct (a (j+1)) (a j)
  exact (g j k).erases x inj (factorSection R _ _ (L.down j))

def walk : Record (fun j => P.error j = w) n b := by
  letI := DistribMulAction.compHom M π
  let F := fun j => R.image (L.F j)
  let a := fun j => R.image_stable (embeddingStable π (L.stable j))
  have e := full_image R L.F L.top L.bot
  let r := CallCost.run F a (fun j => R.image_mono (L.down j)) e.1 (onLayer L g x inj R)
    P w (Record.start (initial x.test _ x.all) b) e.2
  exact ⟨(r.result.recount (Nat.zero_add _)).change
    (fun _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩),r.charges,r.length,r.each⟩

theorem walk_result : (walk L g x inj R P w).result = L.run x inj R P w := by
  simp only [walk,run_result,onLayer_eq]
  rfl

def materialize : Meter L.embedded (n*b) := by
  intro J _ _ x π inj Y _ _ _ R P w
  let z := walk L g x inj R P w
  refine ⟨⟨⟨reply z.result.state,z.result.correct⟩,z.charges.sum,
    z.total.trans (Nat.mul_le_mul_right _ z.result.upper)⟩,?_⟩
  exact congrArg (fun a : Calls.Result (fun j => P.error j = w) n =>
    (⟨reply a.state,a.correct⟩ : P.Solution w)) (walk_result L g x inj R P w)

end QIso.MatrixCost

