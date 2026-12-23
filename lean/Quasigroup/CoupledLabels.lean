import Quasigroup.CoupledNames

/-! Only the first coordinate acts on the orbit labels. The
constraint attached to one label concerns all points in its fiber. -/
set_option autoImplicit false
namespace QIso.Coupled
open Short Schreier Glue
universe u v w z r t
variable {G : Type u} [Group G] {F : Type v} [Group F] {C : Type w} [Group C]
  {Y : Type z} [MulAction G Y] [MulAction F Y] [MulAction C Y]
  {A : Type r}

namespace Data
variable (d : Data G F C Y)

theorem factored (g : G) (x : d.Label) : g • x = d.label (d.left g • d.root x) :=
  d.split_effect _ _

theorem soluble [IsSolvable F] (S : List G) : Soluble.SolubleOn S d.Label := by
  let π := MulAction.toPermHom G d.Label
  have le : d.left.ker ≤ π.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro g h
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    intro x
    change g • x = x
    rw [d.factored,MonoidHom.mem_ker.mp h,one_smul,d.label_root]
  haveI : IsSolvable (G ⧸ d.left.ker) :=
    solvable_of_solvable_injective
      (f := (QuotientGroup.quotientKerEquivRange d.left).toMonoidHom)
      (QuotientGroup.quotientKerEquivRange d.left).injective
  haveI : IsSolvable π.range :=
    solvable_of_surjective (QuotientGroup.lift_surjective_of_surjective _ _
      π.rangeRestrict_surjective le)
  exact Soluble.soluble_image S

variable (c e : Y → A)

def agree (x : d.Label) (g : G) := ∀ y, d.label y = x → c y = e (g • y)

theorem local_task : Soluble.Local (d.agree c e) := by
  intro x a b t h j k y m
  have p : d.label (b⁻¹ • t • y) = b⁻¹ • t • x := by rw [d.map_label,d.map_label,m]
  exact Soluble.colors_local c e y a b t (h y m) (j _ p) (k _ p)

def names (U : List Y) := U.map d.label

theorem all_names {U : List Y} (all : ∀ y, y ∈ U) (x : d.Label) : x ∈ d.names U :=
  List.mem_map.mpr ⟨_,all _,d.label_root x⟩

theorem stable {U : List Y} (all : ∀ y, y ∈ U) (S : List G) :
    Records.Stable S (d.names U) := fun _ _ _ _ => d.all_names all _

theorem total {U : List Y} (all : ∀ y, y ∈ U) (g : G) :
    Soluble.Matches (d.agree c e) (d.names U) g ↔ ∀ y, c y = e (g • y) :=
  ⟨fun h y => h _ (d.all_names all _) y rfl,fun h _ _ y _ => h y⟩

theorem label_count [DecidableEq Y] (U : List Y) :
    (d.names U).toFinset.card ≤ U.toFinset.card := by
  have e : (d.names U).toFinset = U.toFinset.image d.label := by
    ext x
    simp [names]
  rw [e]
  exact Finset.card_image_le

end Data
end QIso.Coupled
