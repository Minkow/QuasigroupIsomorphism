import Quasigroup.FormScanVanish
import Quasigroup.FormScanDecode
import Quasigroup.FormScanTrial

/-! Two distinct fixed hyperplanes span the full space. Thus a special linear action of rank at least three admits no accepted table. The proof works in characteristic two. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p} {N : Subgroup Q.Marginal}
    (T : Realization N)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable (h : (T.E.aut T.overK).range = LinearEquiv.det.ker) (r : 3 ≤ T.rank)
include h r

theorem impossible {Z : T.E.U → T.E.U → T.K} (s : Regular T.E.act Z) : False := by
  let b := (finBasis T.K T.E.U).equivFun
  let i : Fin T.rank := ⟨0,by omega⟩
  let j : Fin T.rank := ⟨1,by omega⟩
  let k : Fin T.rank := ⟨2,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have ik : i ≠ k := by simp [i,k]
  have kj : k ≠ j := by simp [k,j]
  have z : b.symm (Pi.single i 1) = 0 := by
    apply s.reg
    intro y
    let a := b.symm (Pi.single j (b y j))
    have u := vanish T s h b ik a (by simp [a,kj])
    have v := vanish T s h b ij (y-a) (by simp [a])
    have e := s.right (b.symm (Pi.single i 1)) (y-a) a
    rw [sub_add_cancel,v,u,add_zero] at e
    exact e
  have e := congrArg b z
  rw [b.apply_symm_apply,map_zero] at e
  exact one_ne_zero (by simpa using congrFun e i : (1 : T.K) = 0)

theorem misses (S : List N) (gen : groupOf S = ⊤) (D : CyclicField.Data N Q.X)
    (M : CyclicField.Data.Model D T.E.U T.K T.E.act) :
    search S D = none := by
  cases e : search S D with
  | none => rfl
  | some C =>
    obtain ⟨_,t,_⟩ := decode S D M gen (returns S D e)
    exact (impossible T h r t).elim

end QIso.FormScan

