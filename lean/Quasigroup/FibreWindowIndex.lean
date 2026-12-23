import Quasigroup.RootPullback
import Quasigroup.FibreLinkMatrix

/-! A root travels covariantly. Its defining condition on a lift uses the contravariant slot map. The empty root is included. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

def Index (I : Type u) (d : ℕ) := {A : Finset I // A.card ≤ 8*d}

instance (d : ℕ) [Finite I] : Finite (Index I d) := by
  letI := Fintype.ofFinite I
  unfold Index
  infer_instance
instance (d : ℕ) : Nonempty (Index I d) := ⟨⟨∅,by simp⟩⟩

variable [DecidableEq I] {d : ℕ}

def pre (g : H) (i : Index I d) : Index I d :=
  ⟨i.val.image (S.back g),card_image_le.trans i.property⟩

theorem pre_mul (g h : H) (i : Index I d) :
    pre S (g*h) i = pre S h (pre S g i) := by
  apply Subtype.ext
  simp only [pre,S.mul,image_image]

theorem pre_one (i : Index I d) : pre S 1 i = i := by
  apply Subtype.ext
  simp only [pre,S.id,image_id]

def action (d : ℕ) : MulAction H (Index I d) where
  smul g i := pre S g⁻¹ i
  one_smul i := by change pre S (1:H)⁻¹ i = _; rw [inv_one,pre_one]
  mul_smul g h i := by
    change pre S (g*h)⁻¹ i = pre S g⁻¹ (pre S h⁻¹ i)
    rw [mul_inv_rev,pre_mul]

theorem moves (g : H) (i j : Index I d) : letI := action S d
    g • i = j ↔ j.val.image (S.back g) = i.val := by
  letI := action S d
  rw [← eq_inv_smul_iff]
  change i = pre S g⁻¹⁻¹ j ↔ _
  rw [inv_inv,eq_comm]
  exact Subtype.ext_iff

end QIso.FibreWindow

