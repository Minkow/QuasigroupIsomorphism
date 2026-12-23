import Quasigroup.TerminalScanFootprint
import Quasigroup.ExplicitPositionMethods

/-! Transfer a single small-index representation to the computed image. Transport of the action is needed only in the proof of coverage. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open TerminalScan Shifts Short VectorModel Separation FlagScan VectorChain
open Carry Wiring ExplicitPosition
universe u v
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 1200000
variable {C R : Type u} [Group C] [Group R] {I : Type u} {X : I → Axis.{u}}
    {a h d : ℕ}

def transfer (M : Uniform.{u,u,u,u} R X a h) (e : C ≃* R) :
    Uniform.{u,u,u,u} C X a h where
  rep := M.rep.comp e.toMonoidHom
  inj := M.inj.comp e.injective
  cover T _ _ small x := by
    letI := MulAction.compHom T e.symm.toMonoidHom
    obtain ⟨y,f⟩ := M.cover T small x
    refine ⟨y,fun g hg => ?_⟩
    have w : e.symm (e g) • x = x := f (e g) hg
    rwa [e.symm_apply_apply] at w

structure Charts (C : Type u) [Group C] (h d a : ℕ) where
  I : Type u
  [fin : Fintype I]
  axes : I → Axis.{u}
  atlas : Uniform.{u,u,u,u} C axes a h
  price : Budget axes a d

attribute [instance] Charts.fin

end QIso.PositionScan

