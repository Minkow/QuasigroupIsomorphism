import Quasigroup.RowScanPick
import Quasigroup.RowScanField
import Quasigroup.TrimChoose

/-! A local test is prepared only on tall rows. The specification asks for one chart realizing that particular test, with no agreement condition between distinct simple factors. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    {p d l c : ℕ} [Fact p.Prime] (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 870000
open FlagScan
variable (A : ∀ i, Deck (F.Q i).X) (L : List (Source F l))
    (gen : groupOf L = ⊤)

structure Gate (H : Type u) where
  test : H → Bool

abbrev Builder (l : ℕ) :=
  ∀ i, (S : List (Row F l i)) → groupOf S = ⊤ →
    CyclicField.Data (Row F l i) (F.Q i).X → Gate (Row F l i)

variable (B : Builder F l)
def Sound (B : Builder F l) : Prop :=
  ∀ i (S : List (Row F l i)) (g : groupOf S = ⊤) D (T : Realization (Row F l i)),
    19 ≤ T.rank → D.rank = T.rank →
    Nonempty (CyclicField.Data.Model D T.E.U T.K T.E.act) →
    ∃ C : Trim.Choice T, ∀ y, (B i S g D).test y = true ↔ y ∈ C.S.domain

@[noinline] def gate (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c) (gen : groupOf L = ⊤) (i : I) : Gate (Row F l i) :=
  let D := readField F A L vol room law gen i
  if D.rank < l then
    letI := eqRow F A l i
    ⟨fun x => decide (x = 1)⟩
  else B i _ (full F vol room law L gen i) D

variable (cap : 8*d ≤ l^2) (i : I) (live : Live (F.Q i) (p^(l^2)))
include vol room law gen cap live

theorem low (T : Realization (Row F l i)) (sm : T.rank < l) (y : Row F l i) :
    (gate F A L B vol room law gen i).test y = true ↔ y = 1 := by
  have h := (read_correct F vol room law A L gen cap i live T).2.1
  simp only [gate,h,if_pos sm,decide_eq_true_eq]

theorem tall (ok : Sound F B) (wide : 19 ≤ l) (T : Realization (Row F l i))
    (big : l ≤ T.rank) :
    ∃ C : Trim.Choice T, ∀ y, (gate F A L B vol room law gen i).test y = true ↔
      y ∈ C.S.domain := by
  obtain ⟨_,r,M⟩ := read_correct F vol room law A L gen cap i live T
  simp only [gate,r,if_neg big.not_gt]
  exact ok i _ _ _ T (wide.trans big) r M

end QIso.RowScan

