import Quasigroup.AxisScalePull

/-! Project the full answer through a surjection, then compress in the visible group. The counter is read from precisely the joint call on the supplied generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Short Schreier Gluing Tensor CallCost AxisScreen
universe u
variable {G J V I : Type u} [Group G] [Group J] [AddCommGroup V] [DistribMulAction G V]
    (f : J →* G) (σ : G →* Equiv.Perm I) {p d a h b e : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19600
set_option synthInstance.maxHeartbeats 345000

variable [Finite J] [Finite G] [Finite I] [Finite V] (onto : Function.Surjective f)
    (A : FibreAction.Board G) (faithful : A.Based)
    (S : List J) (gen : groupOf S = ⊤)
    (R : letI := Adic.perm σ (ZMod p)
      Section G (I → ZMod p) V)
    (P : Patch G V) (v : V)

structure Counted (W : Set G) (b e : ℕ) extends FibreLeaf.Small W where
  count : Fin (b+1)
  bill : MatrixCost.Bill count.val e

def push (s : letI := DistribMulAction.compHom V f
    FibreLeaf.Small {x | (pull f P).error x = v}) :
    FibreLeaf.Small {g | P.error g = v} := by
  letI := DistribMulAction.compHom V f
  have eq : (reply s.state).Correct (fun x => P.error (f x) = v) := by
    intro x
    change P.error (f x) = v ↔ _
    rw [←error f P x]
    exact s.ok x
  let q := Sims.push f s.state
  have e := KnownBoard.projected f onto (fun g => P.error g = v) eq
  refine ⟨FibreLink.reduce A q,?_,FibreLink.small _ faithful _⟩
  exact fun g => (e g).trans (Soluble.shrink_eq (FibreLink.member_iff A faithful) q g).symm

def execute (r : Paid (σ.comp f) p d a h b e)
    (pass : ∀ t : Fin 3 → G, Covered t p d a h → wordAct V t [0,1,2] = 0) :
    Counted {g | P.error g = v} b e := by
  letI := DistribMulAction.compHom V f
  letI := Adic.perm (σ.comp f) (ZMod p)
  have ready : ∀ t ∈ r.plan.tests, wordAct V t [0,1,2] = 0 :=
    fun t ht => (word f t).trans (pass _ ((r.cov t ht).map f))
  let q := r.charge (through f σ R) ready
  let U := pull f P
  let s := FibreResidual.applySolver S gen U v (erase q.read)
  exact ⟨push f onto A faithful P v s,(q.read S (U.on (groupOf S)) v).2,
    r.detail (through f σ R) ready S (U.on (groupOf S)) v⟩

end QIso.AxisScale

