import Quasigroup.CliffordView
import Quasigroup.JointNaturalActions

/-! The actual special linear or isometry image gives precisely the two alternatives in the existing projective comparison hypothesis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable {N : Subgroup Q.Marginal}

open Gluing Gluing.Patch Frames Invariants
variable {P : Problem.{u,v,w} p} {L : Subgroup P.Marginal}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

namespace View
variable {T : Realization N} (F : View T.E L)

def represent := T.E.act.comp F.group.toMonoidHom

theorem linear (h : (T.E.aut T.overK).range = LinearEquiv.det.ker) :
    LinearCopy F.represent := by
  refine ⟨T.K,T.field,T.space,fun g => T.overK (F.group g),?_⟩
  intro f u
  let e := f.equivOfDetNeZero (u ▸ one_ne_zero)
  have m : e ∈ (T.E.aut T.overK).range := by
    rw [h,MonoidHom.mem_ker]
    apply Units.ext
    rw [LinearEquiv.coe_det]
    exact u
  obtain ⟨g,t⟩ := m
  obtain ⟨g,rfl⟩ := F.group.surjective g
  exact ⟨g,fun x => (DFunLike.congr_fun t x).symm⟩

theorem form (O : Polar.Model T.K T.E.U)
    (h : (T.E.aut T.overK).range = ⁅Embedded.isometries O,Embedded.isometries O⁆) :
    FormCopy F.represent := by
  have r (g : L) : T.E.aut T.overK (F.group g) ∈ Embedded.isometries O := by
    apply Subgroup.commutator_le_self (Embedded.isometries O)
    rw [←h]
    exact ⟨_,rfl⟩
  refine ⟨T.K,T.field,T.space,T.finite,O.B,O.q,fun g => T.overK (F.group g),
    fun g => (r g).1,fun g => (r g).2,?_,?_⟩
  · cases e : O.marked with
    | false => exact Or.inl (O.plain e).1
    | true => exact Or.inr (O.extra e).2
  intro u v a b
  have q : ⁅u,v⁆ ∈ (T.E.aut T.overK).range := by
    rw [h]
    exact Subgroup.commutator_mem_commutator a b
  obtain ⟨g,e⟩ := q
  obtain ⟨g,rfl⟩ := F.group.surjective g
  exact ⟨g,fun x => DFunLike.congr_fun e x⟩

include F in
theorem large (q : Quasi N) (read : T.Split)
    (size : p^(35 * finrank (ZMod p) T.E.U) < Nat.card N) : Large L := by
  have pos : 0 < P.a := F.dim.symm ▸ Module.finrank_pos
  have big : p^(35*P.a) < Nat.card L := by
    rwa [Nat.card_congr F.group.toEquiv,F.dim]
  have irr := F.irr read.simple
  refine ⟨pos,irr,F.classified q,big,?_⟩
  have t (g : L) (x : P.X) : F.space (action L g x) = F.represent g (F.space x) :=
    F.same _ _
  rcases T.kind with h|⟨O,h⟩
  · exact Or.inl ((F.linear h).transport _ _ t)
  exact Or.inr (((F.form O h).transport _ _ t).form pos irr
    ((Nat.one_le_pow _ _ (Fact.out : p.Prime).pos).trans_lt big))

end View

end QIso.Clifford

