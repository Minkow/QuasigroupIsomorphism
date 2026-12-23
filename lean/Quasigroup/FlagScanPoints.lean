import Quasigroup.FlagScanBuild
import Quasigroup.FlagScanFaithful

/-! The joint group can act on a disjoint union of the layers. To sift, test only one copy of each layer basis. No product of vector tables has to be created. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


namespace Equipped
variable (E : Equipped p G V)

abbrev Points := Σ i, (E.flag.A i).V

def eqPoints : DecidableEq E.Points :=
  letI := E.order.dec
  letI : ∀ i, DecidableEq (E.flag.A i).V := fun i => (E.layer i).dec
  inferInstanceAs (DecidableEq (Σ i, (E.flag.A i).V))

def motion : MulAction E.flag.W E.Points where
  smul w x := ⟨x.fst,E.flag.view x.fst w x.snd⟩
  one_smul := by
    rintro ⟨i,x⟩
    change (@Sigma.mk _ (fun j => (E.flag.A j).V) i (E.flag.view i 1 x)) = _
    rw [map_one]
    rfl
  mul_smul := by
    rintro g k ⟨i,x⟩
    change (@Sigma.mk _ (fun j => (E.flag.A j).V) i (E.flag.view i (g*k) x)) = _
    rw [map_mul]
    rfl

def probes : List E.Points :=
  E.order.entries.flatMap fun i => (E.layer i).vectors.map (Sigma.mk i)

theorem probes_base :
    letI := E.motion
    Sims.Base (⊤ : Subgroup E.flag.W) E.probes := by
  letI := E.motion
  intro w _ h
  apply Subtype.ext
  funext i
  have z : E.flag.view i w = 1 := by
    let f := fun g : AddAut (E.flag.A i).V => g.toAddMonoidHom.toZModLinearMap p
    have e : f (E.flag.view i w) = f 1 := by
      apply ((E.layer i).basis p).ext
      intro j
      rw [Deck.basis_eq]
      exact (show Function.Injective (@Sigma.mk _ (fun j => (E.flag.A j).V) i)
        from sigma_mk_injective) (h ⟨i,_⟩ (List.mem_flatMap.mpr ⟨i,E.order.all i,
        List.mem_map.mpr ⟨_,List.get_mem _ j,rfl⟩⟩))
    exact AddEquiv.ext fun x => DFunLike.congr_fun e x
  exact z

end Equipped
end QIso.FlagScan

