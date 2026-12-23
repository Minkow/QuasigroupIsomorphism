import Quasigroup.KernelScanStop
import Quasigroup.QuotientScanEndpoint
import Quasigroup.SiftEmbedding

/-! Extract generators for the stable derived group, the kernel, their intersection and the entire series using two projection tables and one stable derived computation. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C W : Type u} [Group C] [Group W]
    {b t : ℕ} {Q : Finset ℕ}
set_option maxHeartbeats 720000
open QuotientScan NormalList
variable [Finite G] {Y : Type v} [MulAction G Y] [DecidableEq Y]
    (D : Data G) (U : List Y) (S : List G) (m n b : ℕ)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192

structure Files (G : Type u) where
  residual : List G
  kernel : List G
  rows : List (List G)

def compute : Files G :=
  letI := D.dec
  let f := Sims.member U m
  let T := NormalList.fast f S b
  let K := (Sims.lifter D.view D.points U (n+m) S).kernel
  let N := (Sims.lifter D.view D.points U (n+m) T).kernel
  ⟨T,select f K,generate f S b N⟩

omit [Finite G] in
theorem same_kernel : D.view.rangeRestrict.ker = D.view.ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

structure Correct (D : Data G) (b : ℕ) (R : Files G) : Prop where
  stable : groupOf R.residual = finalPart G b
  whole : groupOf R.kernel = D.view.ker
  series : Valid (removed D.view.rangeRestrict b) b R.rows
  small : R.kernel.length ≤ b

variable [Finite Y] (deg : Nat.card Y ≤ m) (image : Nat.card D.X ≤ n)
    (base : Sims.Base (⊤ : Subgroup G) U) (gen : groupOf S = ⊤)
    (room : Nat.card G < 2^(b+1)) (e : Endpoint D.view.rangeRestrict b t Q)
include deg image base gen room e
theorem computed : Correct D b (compute D U S m n b) := by
  letI := D.dec
  have h := Sims.decides deg base
  let T := NormalList.fast (Sims.member U m) S b
  have a : groupOf T = finalPart G b := NormalList.fast_correct h room gen
  have k := (Sims.lifter_exact D.view D.points U (Nat.add_le_add image deg) D.base base S).kernel
  rw [gen,top_inf_eq] at k
  have q := (Sims.lifter_exact D.view D.points U (Nat.add_le_add image deg) D.base base T).kernel
  rw [a,←same_kernel D] at q
  exact ⟨a,(generates h _).trans k,generated h room gen q e.stops,
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (((short h _).trans (in_G _)).trans_lt room))⟩

end QIso.KernelScan

