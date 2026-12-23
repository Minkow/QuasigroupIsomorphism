import Quasigroup.TableProductEmbed

/-! Join the detectors coordinate by coordinate. Each color generates the whole retained product, including the empty product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.TableProduct
open Subgroup Moving Detector
universe u v w t
variable {ι : Type u} {W : ι → Type v} [∀ i, Group (W i)]
    {T : ∀ i, Subgroup (W i)} {J : ι → Type w} {p m : ℕ} [Fact p.Prime]
    [DecidableEq ι]
set_option maxHeartbeats 840000

variable [Finite ι] [∀ i, Finite (W i)] (A : ∀ i, Detector.Table p m (T i) (J i))

def join (pos : 0 < m) : Detector.Table p m (Subgroup.pi Set.univ T) ((i : ι) × J i) where
  U a x := ((A x.1).U a x.2).map (hook W x.1)
  signs a x := hook W x.1 ((A x.1).signs a x.2)
  mark a x := embed x.1 ((A x.1).mark a x.2)
  covers a := by
    apply Subgroup.pi_le_iff.mpr
    intro i
    refine (Subgroup.map_mono (f := hook W i) ((A i).covers a)).trans ?_
    rw [Subgroup.map_iSup]
    exact iSup_le fun x => le_iSup (fun y : (i : ι) × J i => ((A y.1).U a y.2).map (hook W y.1)) ⟨i,x⟩
  comm := by
    rintro a b ab ⟨i,j⟩ ⟨k,l⟩ ⟨_,x,mx,rfl⟩
    apply exchange
    change (A i).signs b j * Pi.mulSingle k x i = Pi.mulSingle k x i * (A i).signs b j
    by_cases h : i = k
    · subst k; rw [Pi.mulSingle_eq_same]; exact (A i).comm a b ab j l ⟨x,mx⟩
    rw [Pi.mulSingle_eq_of_ne h,one_mul,mul_one]
  size a x := ((A x.1).map (hook W x.1)).size a x.2
  pos := pos

end QIso.TableProduct

