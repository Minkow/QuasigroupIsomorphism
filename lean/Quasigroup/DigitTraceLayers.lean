import Quasigroup.DigitTraceLog
import Quasigroup.CallCostGuide

/-! Attach the prime solver counters to the true descending power filtration. The induction starts with the prefix already charged on earlier components. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DigitTrace
open CallCost Gluing Gluing.Calls Tensor Adic
universe u
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    {R : Type} {Y : Type u} [AddCommGroup R] [AddCommGroup Y] [DistribMulAction G Y] [Finite Y]
    {n a p e : ℕ} {b : Prices} {σ : G →* Equiv.Perm I}
    (S : letI := perm σ R; Section G (I → R) Y)
    (f : ℤ →+ R) (onto : Function.Surjective f)
    (kill : ∀ x : R, p^e • x = 0)
    (q : Adic.Prepared σ p a) (cost : Priced q b)
    (pass : ∀ s ∈ q.tests, wordAct Y s [0,1,2] = 0)
    (P : Patch G Y) (y : Y) {A : G → Prop} (x : Result A n) (r : Log x.calls b)
set_option maxHeartbeats 2320000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 12500

def stages (j : ℕ) (_ : j < e) :
    letI := perm σ R
    letI := Adic.layerAct S p j
    Task G (Adic.Layer S p j) b.mixed := by
  letI := perm σ R
  letI := perm σ (ZMod p)
  letI := Adic.layerAct S p j
  exact (cost.base (Adic.source σ f onto p j S) (fun s m => inherits S p j (pass s m))).read

def powered :
    Log (Adic.digits σ S f onto kill q.solve pass P y x).calls b := by
  letI := perm σ R
  letI := perm σ (ZMod p)
  have d (z : I → R) : p^e • z = 0 := funext fun i => kill (z i)
  let u := stages (e := e) S f onto q (@cost) pass
  let h := CallCost.run (cut S p) (invariant S p) (descends S p) (begins S p) u P y
    (r.put x) (ends S p d)
  let z := LayerBill.finish (cut S p) (invariant S p) (descends S p) (begins S p) u P y
    (r.put x) r.detail
    (fun j _ =>
      letI := Adic.layerAct S p j
      cost.detail (Adic.source σ f onto p j S) (fun s m => inherits S p j (pass s m)))
    (ends S p d)
  refine (Log.take b h z).cast (congrArg Result.calls ?_)
  unfold h
  rw [run_result]
  unfold Adic.digits
  congr 1
  funext j hj
  letI := Adic.layerAct S p j
  exact (cost.base (Adic.source σ f onto p j S) (fun s m => inherits S p j (pass s m))).same

end QIso.DigitTrace

