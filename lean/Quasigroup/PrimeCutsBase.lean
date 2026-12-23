import Quasigroup.PrimeCutsInput
import Quasigroup.SiftReader

/-! A vector basis suffices for all membership queries at a given input projection. Its length is the original prime-field dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Short Schreier
namespace Input
variable (D : Input G) (B : D.Answer l)

abbrev Basis := Module.Basis (Fin D.d) (ZMod D.p) D.V

def vectors (b : D.Basis) : List D.V := List.ofFn fun i => b i

theorem vector_length (b : D.Basis) : (D.vectors b).length = D.d := by
  simp [vectors]

theorem base_of_basis (b : D.Basis) : Sims.Base (⊤ : Subgroup D.X) (D.vectors b) := by
  intro g _ h
  let f (x : D.X) := (SmallSlot.action D.X D.V x).toAddMonoidHom.toZModLinearMap D.p
  have e : f g = f 1 := by
    apply b.ext
    intro i
    change g • b i = (1 : D.X) • b i
    rw [h (b i) (List.mem_ofFn.mpr ⟨i,rfl⟩),one_smul]
  exact D.faithful (AddEquiv.ext (fun x => DFunLike.congr_fun e x))

variable [DecidableEq D.V]

def packed (b : D.Basis) (S : List D.X) :=
  Sims.prepare (D.vectors b) (D.p^D.d) S

theorem packed_exact (b : D.Basis) (S : List D.X) (g : D.X) :
    (D.packed b S).test g = true ↔ g ∈ groupOf S :=
  Sims.prepare_exact D.size.le (D.base_of_basis b) g

theorem packed_keys (b : D.Basis) (S : List D.X) :
    (D.packed b S).keys.length ≤ D.d * D.p^D.d :=
  (Sims.prepare_keys ..).trans (by rw [D.vector_length])

theorem packed_reads (b : D.Basis) (S : List D.X) (g : D.X) :
    Sims.reads (D.vectors b) (D.packed b S).keys g ≤ D.d * (2*(D.d * D.p^D.d)+1) :=
  (Sims.prepared_reads (D.vectors b) _ S g).trans (by rw [D.vector_length])

end Input

end QIso.PrimeCuts

