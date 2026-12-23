import Quasigroup.TerminalScanInputs

/-! Keep the prime modules when restricting the original group. Restrict their acting groups to the actual images. No decomposition into primitive factors is inherited. -/
set_option autoImplicit false
namespace QIso.ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
universe u v
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    (D : I → Input G) (f : J →* G)
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

def restrict (i : I) : Input J where
  p := (D i).p
  X := ((D i).view.comp f).range
  view := ((D i).view.comp f).rangeRestrict
  onto := MonoidHom.rangeRestrict_surjective _
  V := (D i).V
  faithful := fun x y h => Subtype.ext ((D i).faithful (show SmallSlot.action (D i).X (D i).V x.val =
    SmallSlot.action (D i).X (D i).V y.val from h))

theorem volume_eq [Fintype I] : PrimeCuts.volume (restrict D f) = PrimeCuts.volume D := rfl

theorem primes (e : Function.Injective (fun i => (D i).p)) :
    Function.Injective (fun i => (restrict D f i).p) := e

theorem kernel : start (restrict D f) = (start D).comap f := by
  ext x
  simp only [start,mem_comap,mem_iInf,MonoidHom.mem_ker]
  exact ⟨fun a i => congrArg Subtype.val (a i),fun a i => Subtype.ext (a i)⟩

end QIso.ResidualScan

