import Quasigroup.JointCopyTests

/-! The proposition used at all joint leaves is equivalent to a concrete local test on the computed lists. It can be audited before attempting a lift. -/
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

namespace FormDecoder
variable (D : FormDecoder.{u,v,w} p m k c) {Q} (s : Q.Input) (f : Q.Fits m) (a : Q.Base k)
  (b : Q.flip.Base k)

def linearFlag :=
  let d := D.decoder.theory Q f a
  let A := d.anchor s a f D.high
  (A.probe (c := c) a f D.high (A.ready a f D.high) (d.generators s a f D.high)).test

theorem linearFlag_iff : D.linearFlag s f a = true ↔ LinearType (Q.series 3) := by
  rw [←Q.thirds_eq s]
  let d := D.decoder.theory Q f a
  let A := d.anchor s a f D.high
  exact (A.probe (c := c) a f D.high (A.ready a f D.high)
    (d.generators s a f D.high)).correct

theorem simple : ¬ Reducible (Q.preimage (D.decoder.side s f a).R) p Q.X :=
  ((D.decoder.theory Q f a).anchor s a f D.high).simple_action a f D.high

def observe := Q.isProduct s (D.decoder.side s f a) ||
  naturalTest s || (D.linearFlag s f a && dualTest s)

include b in
theorem observe_iff : D.observe s f a = true ↔ Q.Matched := by
  let F := D.decoder.side s f a
  let H := D.decoder.side (Q := Q.flip) s f.flip b
  have l := D.decoder.recovered s f a
  have r := D.decoder.recovered (Q := Q.flip) s f.flip b
  have e := copyTests F H l r s a.pos (D.simple s f a) (D.simple (Q := Q.flip) s f.flip b)
  rw [observe,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,or_assoc,
    free_iff F H l s,e.1,e.2,linearFlag_iff]
  rfl

include D in
theorem law_iff : MatchLaw.{u,v,w} p m k ↔
    ∀ (Q : Problem.{u,v,w} p) (s : Q.Input) (f : Q.Fits m) (a : Q.Base k),
      Q.flip.Base k → D.observe s f a = true := by
  refine ⟨fun h Q s f a b => (D.observe_iff s f a b).mpr (h Q f a b),?_⟩
  intro t Q f a b
  letI := Fintype.ofFinite Q.G
  let S : Q.Input := ⟨Finset.univ.toList,by
    apply top_unique
    exact fun g _ => Subgroup.subset_closure (Finset.mem_toList.mpr (Finset.mem_univ g))⟩
  exact (D.observe_iff S f a b).mp (t Q S f a b)

end FormDecoder

end QIso.Tensor.Problem
