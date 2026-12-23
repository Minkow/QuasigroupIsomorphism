import Quasigroup.CyclicFieldReference
import Quasigroup.CyclicFieldDecode

/-! Every minimal cyclic space in a homogeneous sum realizes the same reference action. One summand projection is nonzero on the chosen generator and hence an isomorphism. Neither the projection nor the reference space is supplied to the computation. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u v w
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
    {N : Subgroup Q.Marginal} (T : Realization N) (P : T.Split)
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 790000


attribute [local instance] natural
variable [DecidableEq Q.X] [Fintype Q.X] (S : List N) (gen : groupOf S = ⊤) {x : Q.X}

include P in
theorem copy (m : Minimal S x) :
    letI := move S gen x
    ∃ e : primary S x ≃+ T.E.U, ∀ (g : N) v, e (g • v) = T.E.act g (e v) := by
  letI := move S gen x
  have b : P.b x ≠ 0 := fun h => m.1 (P.b.injective (h.trans (map_zero _).symm))
  obtain ⟨j,t⟩ := Function.ne_iff.mp b
  let f : primary S x →+ T.E.U :=
    AddMonoidHom.mk' (fun v : primary S x => P.b v.val j) (fun v w => by simp)
  have ne : f ≠ 0 := fun e => t (DFunLike.congr_fun e (point S x))
  have r (g : N) (z : primary S x) : f (g • z) = g • f z :=
    P.moves g z.val j
  let e := AddEquiv.ofBijective f
    ⟨(spans S gen m).injective f r ne,(reference T P).surjective f r ne⟩
  exact ⟨e,r⟩

include P in
theorem chart (m : Minimal S x) :
    letI := move S gen x
    ∃ B : Chart N (primary S x) T.E.U T.K, B.ρ = T.E.act := by
  letI := move S gen x
  obtain ⟨e,h⟩ := copy T P S gen m
  refine ⟨⟨e,T.E.act,h,T.overK,fun f t => ?_⟩,rfl⟩
  obtain ⟨c,r,_⟩ := P.field_exact f t
  exact ⟨c,fun z => DFunLike.congr_fun r z⟩
end QIso.CyclicField

