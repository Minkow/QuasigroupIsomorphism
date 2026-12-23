import Quasigroup.CutPrice
import Quasigroup.CutProduct
import Quasigroup.CutScan

/-! Read the individual quasisimple groups from the intrinsic residual. Forgetting repeated coordinates gives a section with central kernel even without a recognition theorem for their representations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {I : Type w} (B : I → Block.{u,v} G m)

variable [Finite G]

def read (i : I) : residual m (⊤ : Subgroup G) →* (B i).R :=
  ((B i).view.comp (residual m (⊤ : Subgroup G)).subtype).codRestrict (B i).R
    (fun x => within_row B i (contained B x.property))

theorem read_sur (i : I) : Function.Surjective (read B i) := by
  intro x
  have h : x.val ∈ (residual m (⊤ : Subgroup G)).map (B i).view := by
    rw [Block.image]
    exact x.property
  obtain ⟨g,b,e⟩ := mem_map.mp h
  exact ⟨⟨g,b⟩,Subtype.ext e⟩

theorem read_sep (s : Separates B) :
    ∀ x y, (∀ i, read B i x = read B i y) → x = y :=
  fun x y h => Subtype.ext (s x y (fun i => congrArg Subtype.val (h i)))

theorem read_choice [Fintype I] : ∃ J, Choice (read B) J := by
  let F := scalar (read B)
  let d (i : I) := decide (F i = ⊤)
  let t (i j : I) := decide (F i = F j)
  have r := representatives d t F ⊤ Finset.univ.toList (fun _ => decide_eq_true_iff)
    (fun _ _ _ => decide_eq_true_iff)
  refine ⟨(select d t Finset.univ.toList).toFinset,?_⟩
  constructor <;> simp only [List.mem_toFinset]
  · exact r.live
  · exact List.inj_on_of_nodup_map r.nodup
  exact fun i => r.covers i (by simp)

variable (s : Separates B) {J : Finset I} (e : Choice (read B) J)

def reduced (s : Separates B) (e : Choice (read B) J) :
    Section G (∀ j : J, (B j.val).R) where
  domain := residual m ⊤
  map := sample (read B) J
  onto := Choice.full (fun i => (B i).type) (read_sur B) e
  small := isSolvable_of_comm (fun x y => Subtype.ext
    (mem_center_iff.mp (e.central (read_sep B s) y.property) x.val))

end QIso.Cut

