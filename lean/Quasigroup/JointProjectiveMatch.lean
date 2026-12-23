import Quasigroup.JointNaturalActions

/-! Only the projective isomorphism of the two simple quotients is used. The resulting intertwiners on the fourth derived group are exact in the original coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Frames

namespace NaturalAction
variable {Q} {R : Subgroup Q.Marginal} (pos : 0 < Q.a)
  (irr : ¬ Reducible (Q.preimage R) p Q.X)

variable (law : ClassicalLaw.{u,v,w} p m k) (high : 40*m ≤ k)
  (f : Q.Fits m) (a : Q.Base k)

variable (graphs : ProjectiveLaw.{u,v,w} p)

variable {q n : ℕ} (F : Q.SideProfile m q n) (H : Q.flip.SideProfile m q n)
  (l : F.recoveredN) (r : H.recoveredN) (b : Q.flip.Base k)

include graphs law high f a b l r in
theorem agrees : Q.Matched := by
  let T := F.pair H Q.marginalPair
  by_cases t : T.Full
  · refine Or.inl (fun x h => ?_)
    obtain ⟨g,u,v⟩ := t (⟨x,(show Q.series 3 = F.R from l) ▸ h⟩ : F.R) 1
    exact ⟨g.val,congrArg Subtype.val u,congrArg Subtype.val v⟩
  obtain ⟨i,d⟩ := recovered (R := F.R) law high f a l
  have j := (recovered (R := H.R) law high f.flip b r).1
  let C := F.fourthCore H Q.marginalPair l r
  have y := abelian j.positive j.simple
  rcases graphs Q F.R H.R i j (T.graph i.quasi j.quasi t) with h|h
  · obtain ⟨u,e⟩ := h.onCore T C i.quasi j.quasi t y
    exact Or.inr (.inl ⟨u,e⟩)
  obtain ⟨u,e⟩ := h.onCore T C i.quasi j.quasi t y
  rcases d with lin | ⟨w,s⟩
  · exact Or.inr (.inr ⟨(show Q.series 3 = F.R from l).symm ▸ lin,u,e⟩)
  exact Or.inr (.inl ⟨w.trans u,fun g x =>
    (congrArg u (s (C.X g) x)).trans (e g (w x))⟩)

include graphs law high in
theorem matchLaw : FormDecoder.MatchLaw.{u,v,w} p m k := by
  apply (law.local_tests high).mpr
  intro W s d u v
  let D := law.decoder high
  apply (D.observe_iff s d u v).mpr
  exact agrees law high d u graphs _ _ (D.decoder.recovered s d u)
    (D.decoder.recovered (Q := W.flip) s d.flip v) v

end NaturalAction

end QIso.Tensor.Problem
