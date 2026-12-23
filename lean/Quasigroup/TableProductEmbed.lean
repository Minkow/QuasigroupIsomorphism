import Quasigroup.DetectorImage

/-! A detector supported in one coordinate is compatible with every other coordinate of the retained group. -/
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

abbrev hook (W : ι → Type v) [∀ i, Group (W i)] (i : ι) := MonoidHom.mulSingle W i

theorem exchange (i : ι) (x y : W i) (g : ∀ j, W j) (e : x*g i = g i*y) :
    hook W i x*g = g*hook W i y := by
  change Pi.mulSingle i x * g = g * Pi.mulSingle i y
  funext j
  simp only [Pi.mul_apply]
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same,Pi.mulSingle_eq_same,e]
  rw [Pi.mulSingle_eq_of_ne h,Pi.mulSingle_eq_of_ne h,one_mul,mul_one]

def embed (i : ι) {P : Subgroup (W i)} {s : W i} (A : Marker p (T i) P s) :
    Marker p (Subgroup.pi Set.univ T) (P.map (hook W i)) (hook W i s) where
  power := A.power.map _
  rotate := (descend (hook W i) A).rotate
  twist := (descend (hook W i) A).twist
  mix := (descend (hook W i) A).mix
  commutes h := exchange i _ _ h.val (A.commutes ⟨h.val i,h.property i trivial⟩)
  normalizes := by
    rintro h ⟨_,x,k,rfl⟩
    obtain ⟨y,e⟩ := A.normalizes ⟨h.val i,h.property i trivial⟩ ⟨x,k⟩
    exact ⟨(hook W i).subgroupMap P y,exchange i _ _ h.val e⟩

end QIso.TableProduct

