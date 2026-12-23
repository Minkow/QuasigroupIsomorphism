import Quasigroup.QuotientScanBundle
import Quasigroup.RowScanLocal

/-! A short flag needs no additional action. The computed group already equals the prime core. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest RowScan
variable {p d l c : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
    {G : Type u} [Group G] [Finite G] [DistribMulAction G V]
    (A : Deck V) (S : List G) (gen : groupOf S = ⊤)
    (E : Equipped p G V) (P : Planner.{u} p)
    (f : Function.Injective (SmallSlot.action G V)) (law : PrimitiveLaw.{u,u,u} p c)
    (cheap : needed c A.vectors.length ≤ l^2/2) (large : 8*A.vectors.length ≤ l^2/2)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

def output (l : ℕ) (gen : groupOf S = ⊤) (f : Function.Injective (SmallSlot.action G V))
    (law : PrimitiveLaw.{u,u,u} p c) (cheap : needed c A.vectors.length ≤ l^2/2)
    (large : 8*A.vectors.length ≤ l^2/2) : Output G p l :=
  if E.narrow l then ⟨E.kernelKeys A S,Data.empty _⟩ else
    fromLayout A S E P (E.bundle gen) l gen f law cheap large
      ((E.volume gen).le.trans_eq (A.length p).symm)

include gen f law cheap large
theorem output_list :
    (output A S E P l gen f law cheap large).list = localKeys A S E P l gen f law cheap large := by
  rw [output,localKeys]
  split <;> rfl

theorem output_exact (wide : 19 ≤ l) :
    let R := output A S E P l gen f law cheap large
    ∃ M : WideCut G p A.vectors.length l, Valid p A.vectors.length l R M := by
  by_cases h : E.narrow l = true
  · obtain ⟨⟨M,a⟩,b⟩ := RowScan.local_exact A S gen E P f law cheap large wide
    rw [localKeys,if_pos h] at a b
    rw [output,if_pos h]
    have u : domain p l G ≤ M.cut.ambient := by
      rw [E.early f h,E.flag.kernel_eq f]
      exact M.lower
    exact ⟨M,a,fun x => iff_of_true rfl (u x.property),
      ⟨Nat.zero_le _,Data.no_points.le.trans (Nat.zero_le _),fun _ => Data.no_points⟩,b⟩
  rw [output,if_neg h]
  exact layout_exact A S gen E P f law cheap large (E.bundle gen) _ wide

end QIso.QuotientScan

