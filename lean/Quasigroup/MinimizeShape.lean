import Quasigroup.AdaptiveShape
import Quasigroup.PositionScan

/-! The projection subgroups in the proof are never computed.
For each coordinate test the supplied generators on the original point.
Dimension is a safe upper bound on the length. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Matrix (SpecialLinearGroup)
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
universe u v w t r
variable {I : Type t} [Fintype I]
open PairedProjection Position Short
variable (K : I → Type u) [∀ i, Field (K i)] [∀ i, Finite (K i)]
  (N : I → Type v) [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
variable {X : Type w} [MulAction (ProductGroup K N) X]
    [DecidableEq X] [∀ i s, Fintype (Slot K N i s)] [∀ i s, DecidableEq (Slot K N i s)]
    (S : ∀ i, List (SpecialLinearGroup (N i) (K i))) (ys : ∀ i s, List (Slot K N i s))
    (x : X)

def seek (i : I) : Option ℕ :=
  letI := MulAction.compHom X
    (MonoidHom.mulSingle (fun j => SpecialLinearGroup (N j) (K j)) i)
  scan (S i) (ys i) x (Fintype.card (N i))

def lengthAt (i : I) : ℕ := (seek K N S ys x i).getD 0

omit [Fintype I] [∀ i, Finite (K i)] [DecidableEq X] [∀ i s, Fintype (Slot K N i s)]
    [∀ i s, DecidableEq (Slot K N i s)] in
theorem fits_action (i : I) (s : ℕ) (gen : groupOf (S i) = ⊤)
    (full : ∀ y, y ∈ ys i s) :
    letI := MulAction.compHom X
      (MonoidHom.mulSingle (fun j => SpecialLinearGroup (N j) (K j)) i)
    fits K N (MulAction.stabilizer (ProductGroup K N) x) i s ↔
      ∃ y ∈ ys i s, Supports (S i) x y := by
  constructor
  · rintro ⟨y,ok⟩
    exact ⟨y,full _,fun a _ => ok a⟩
  rintro ⟨y,_,ok⟩
  exact ⟨y,fun a => ok a (by rw [gen]; exact Subgroup.mem_top _)⟩

omit [Fintype I] [∀ i, Finite (K i)] in
theorem minimizes (i : I) (gen : groupOf (S i) = ⊤) (full : ∀ s y, y ∈ ys i s)
    {s : ℕ} (le : s ≤ Fintype.card (N i))
    (can : fits K N (MulAction.stabilizer (ProductGroup K N) x) i s) :
    let m := lengthAt K N S ys x i
    seek K N S ys x i = some m ∧
    fits K N (MulAction.stabilizer (ProductGroup K N) x) i m ∧ m ≤ s := by
  letI := MulAction.compHom X
    (MonoidHom.mulSingle (fun j => SpecialLinearGroup (N j) (K j)) i)
  obtain ⟨m,e,h,a⟩ := completes (S i) (ys i) x le
    ((fits_action K N S ys x i s gen (full s)).mp can)
  change seek K N S ys x i = some m at e
  simp only [lengthAt,e,Option.getD_some,true_and]
  exact ⟨(fits_action K N S ys x i m gen (full m)).mpr a,h⟩

end QIso.SmallIndex
