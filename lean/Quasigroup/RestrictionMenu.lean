import Quasigroup.RestrictionSource

/-! One child per source chart. Along a fixed source path the child pools of target restrictions grow multiplicatively in the depth only. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Restriction
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration GraphCover
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {J : Type w} {Z : Type v}
variable {G : Finset (Cell t → Z)} {F : Cell s → Z} {e₀ : Move s t}

variable (G : Finset (Cell t → Z)) (N : (Cell t → Z) → List (Chart t))
    (e₀ : Move s t) (a : Chart s)

def rowPool (y : Cell t → Z) (c : Chart t) : Finset (Cell (e₀.send a).domain → Z) :=
  if h : c.domain = (e₀.send a).domain then {retype h (Plot.restrict y c)} else ∅

def menu := G.biUnion fun y => (N y).toFinset.biUnion (rowPool e₀ a y)

theorem menu_cap (b : ∀ y, (N y).length ≤ fan T) : (menu G N e₀ a).card ≤ G.card * fan T := by
  apply card_biUnion_le_card_mul
  intro y _
  refine (card_biUnion_le_card_mul _ _ 1 ?_).trans ?_
  · intro c _
    unfold rowPool
    split <;> simp
  rw [mul_one]
  exact (List.toFinset_card_le _).trans (b y)

theorem includes (e : Move s t) (y : Cell t → Z) (h : y ∈ G)
    (same : ∀ x, y (e.act x) = F x) (c : e.send a ∈ N y) :
    Panel.allowed (menu G N e₀ a) (Plot.restrict F a) id (project e₀ e a) := by
  obtain ⟨z,m⟩ := restriction e₀ e a same
  refine ⟨_,mem_biUnion.mpr ⟨y,h,mem_biUnion.mpr
    ⟨e.send a,List.mem_toFinset.mpr c,?_⟩⟩,m⟩
  rw [rowPool,dif_pos z]
  exact mem_singleton_self _

theorem inherit_regular (v : Regular G F e₀ n W d η ζ)
    {M : List (Chart s)} (c : a ∈ M)
    (y : ∀ y ∈ G, ∀ e : Move s t, (∀ x, y (e.act x) = F x) →
      (M.map e.send).Perm (N y)) :
    Regular (menu G N e₀ a) (Plot.restrict F a) (project e₀ e₀ a) n W d η ζ := by
  apply child v a
  rintro e ⟨j,m,h⟩
  exact includes G N e₀ a e j m h
    ((y j m e h).mem_iff.mp (List.mem_map.mpr ⟨a,c,rfl⟩))

end QIso.Restriction

