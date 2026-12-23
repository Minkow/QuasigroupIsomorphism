import Quasigroup.CliffordReading
import Quasigroup.CutCoverKeys

/-! Transport a recognized constituent to a tensor marginal of any other problem, including a marginal formed for the sole purpose of comparing two occurrences. -/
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

structure View (E : Embedded N) (L : Subgroup P.Marginal) where
  group : L ≃* N
  space : P.X ≃+ E.U
  same : ∀ g x, space (action L g x) = E.act (group g) (space x)

namespace View
variable {E : Embedded N} (F : View E L)

def insert : P.X →+ Q.X := E.inc.comp F.space.toAddMonoidHom

theorem mono : Function.Injective F.insert := E.inj.comp F.space.injective

theorem agrees (g : L) (x : P.X) :
    F.insert (action L g x) = action N (F.group g) (F.insert x) := by
  change E.inc (F.space (action L g x)) = action N (F.group g) (E.inc (F.space x))
  rw [F.same,E.eqn]

include F

theorem classified (q : Quasi N) : Quasi L :=
  Cut.descends (f := F.group.symm.toMonoidHom) F.group.symm.surjective q
    (by rw [(MonoidHom.ker_eq_bot_iff _).mpr F.group.symm.injective]; exact bot_le)

theorem dim : P.a = finrank (ZMod p) E.U := by
  let b : P.X ≃ₗ[ZMod p] E.U :=
    F.space.toLinearEquiv (fun a x => map_smul (F.space.toAddMonoidHom.toZModLinearMap p) a x)
  exact b.finrank_eq

theorem irr (m : IsSimpleModule (algebra Q.Marginal.subtype N) E.inside) :
    ¬ Reducible (P.preimage L) p P.X := by
  rintro ⟨D,h,lo,hi⟩
  let Y := D.toAddSubgroup.map F.insert
  have stable (g : N) (x : Q.X) (b : x ∈ Y) : Q.Marginal.subtype g.val x ∈ Y := by
    obtain ⟨g,rfl⟩ := F.group.surjective g
    obtain ⟨y,hy,rfl⟩ := b
    obtain ⟨a,u⟩ := (SmallSlot.action P.G P.X).rangeRestrict_surjective g.val
    have t : P.singleMap a = g.val := u
    have s : action L g y ∈ D.toAddSubgroup := by
      change g.val.val y ∈ _
      rw [←t]
      exact h ⟨a,show P.singleMap a ∈ L by rw [t]; exact g.property⟩ y hy
    exact ⟨_,s,F.agrees g y⟩
  let Z := invariant Q.Marginal.subtype N Y stable
  have sub : Z ≤ E.inside := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨F.space x,rfl⟩
  have nz : Z ≠ ⊥ := by
    intro eq
    apply lo
    apply bot_unique
    intro x hx
    have z : F.insert x ∈ Z := ⟨x,hx,rfl⟩
    rw [eq,Submodule.mem_bot] at z
    exact F.mono (z.trans (map_zero _).symm)
  have eq : Z = E.inside :=
    sub.eq_or_lt.resolve_right (fun t => nz ((isSimpleModule_iff_isAtom.mp m).2 _ t))
  apply hi
  apply top_unique
  intro x _
  have b : F.insert x ∈ Z := eq.symm ▸ (show F.insert x ∈ E.inside from ⟨F.space x,rfl⟩)
  obtain ⟨y,m,e⟩ := (show F.insert x ∈ Y from b)
  exact F.mono e ▸ (show y ∈ D from m)

end View

end QIso.Clifford

