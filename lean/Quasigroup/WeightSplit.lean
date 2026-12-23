import Quasigroup.WeightSeries

/-!
# Splitting a weighted series at any normal subgroup

If the new kernel is invisible in the first simple quotient, the
quotient descends. If it is visible, it surjects and the old kernel
already surjects onto the new image. In each case one occurrence is
assigned to exactly one side.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup
universe u
variable {G H T : Type u} [Group G] [Group H] [Group T]
  {w : Weight.{u}} {x y : ℝ} (q : G →* T) (f : G →* H)

theorem descend (hf : Function.Surjective f) (le : f.ker ≤ q.ker) :
    ∃ d : H →* T, ∀ g, d (f g) = q g := by
  choose b hb using hf
  have read (h : H) (g : G) (e : f g = h) : q (b h) = q g :=
    Diagonal.forced_value le ((hb h).trans e.symm)
  let d : H →* T := {
    toFun h := q (b h)
    map_one' := (read 1 1 (map_one f)).trans (map_one q)
    map_mul' a b' := (read (a*b') (b a*b b') (by rw [map_mul,hb,hb])).trans (map_mul q _ _)
  }
  exact ⟨d,fun g => read _ g rfl⟩

theorem invisible (hq : Function.Surjective q) (hf : Function.Surjective f)
    (le : f.ker ≤ q.ker) :
    ∃ (d : H →* T) (a : q.ker →* d.ker), Function.Surjective d ∧
      Function.Surjective a ∧ Nonempty (a.ker ≃* f.ker) := by
  obtain ⟨d,h⟩ := descend q f hf le
  let a : q.ker →* d.ker := (f.comp q.ker.subtype).codRestrict d.ker fun g =>
    MonoidHom.mem_ker.mpr ((h _).trans (MonoidHom.mem_ker.mp g.property))
  have hd : Function.Surjective d := by
    intro t
    obtain ⟨g,rfl⟩ := hq t
    exact ⟨_,h g⟩
  have ha : Function.Surjective a := by
    intro x
    obtain ⟨g,hg⟩ := hf x.val
    have hx : g ∈ q.ker := by
      rw [MonoidHom.mem_ker,← h,hg]
      exact x.property
    exact ⟨⟨g,hx⟩,Subtype.ext hg⟩
  let b : a.ker →* f.ker :=
    (q.ker.subtype.comp a.ker.subtype).codRestrict _ (fun g =>
      MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp g.property)))
  refine ⟨d,a,hd,ha,⟨MulEquiv.ofBijective b ⟨?_,?_⟩⟩⟩
  · intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun k : f.ker => k.val) e))
  · intro g
    exact ⟨⟨⟨g.val,le g.property⟩,MonoidHom.mem_ker.mpr (Subtype.ext g.property)⟩,rfl⟩

theorem kernel_swap :
    Nonempty ((f.comp q.ker.subtype).ker ≃* (q.comp f.ker.subtype).ker) := by
  refine ⟨{
    toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
    invFun y := ⟨⟨y.val.val,y.property⟩,y.val.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_mul' _ _ := rfl
  }⟩

theorem visible [IsSimpleGroup T] (hq : Function.Surjective q) (hf : Function.Surjective f)
    (seen : ¬ f.ker ≤ q.ker) :
    Function.Surjective (q.comp f.ker.subtype) ∧ Function.Surjective (f.comp q.ker.subtype) := by
  have hu : f.ker.map q = ⊤ :=
    ((inferInstance : f.ker.Normal).map q hq).eq_bot_or_eq_top.resolve_left
      (fun e => seen ((Subgroup.map_eq_bot_iff _).mp e))
  have onto (t : T) : ∃ x ∈ f.ker, q x = t := mem_map.mp (by rw [hu]; trivial)
  constructor
  · intro t
    obtain ⟨g,hg,e⟩ := onto t
    exact ⟨⟨g,hg⟩,e⟩
  · intro t
    obtain ⟨g,rfl⟩ := hf t
    obtain ⟨k,hk,e⟩ := onto (q g)
    have h : g*k⁻¹ ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
    refine ⟨⟨_,h⟩,?_⟩
    change f (g*k⁻¹) = _
    rw [map_mul,map_inv,MonoidHom.mem_ker.mp hk,inv_one,mul_one]

namespace Series

theorem split (m : Series w G x) (f : G →* H) (hf : Function.Surjective f) :
    ∃ a b, Series w f.ker a ∧ Series w H b ∧ x = a + b := by
  induction m generalizing H with
  | nil =>
    letI := hf.subsingleton
    exact ⟨0,0,.nil,.nil,(add_zero _).symm⟩
  | @step G T _ _ s r q hq _ ih =>
    by_cases le : f.ker ≤ q.ker
    · obtain ⟨d,a,hd,ha,⟨e⟩⟩ := invisible q f hq hf le
      obtain ⟨b,c,hb,hc,eq⟩ := ih a ha
      exact ⟨_,_,hb.transport e,.step d hd hc,by rw [eq,add_assoc]⟩
    · obtain ⟨onto,keep⟩ := visible q f hq hf le
      obtain ⟨e⟩ := kernel_swap q f
      obtain ⟨b,c,hb,hc,eq⟩ := ih _ keep
      exact ⟨_,_,.step _ onto (hb.transport e),hc,by rw [eq,add_right_comm]⟩

theorem unique (m : Series w G x) (n : Series w G y) : x = y := by
  induction m generalizing y with
  | nil => exact n.trivial.symm
  | step q hq _ ih =>
    obtain ⟨_,_,a,b,eq⟩ := n.split q hq
    rw [eq,ih a,b.simple]

end Series

def Weight.total (w : Weight.{u}) (G : Type u) [Group G] [Finite G] : ℝ :=
  (series_exists w G).choose

theorem Weight.series (w : Weight.{u}) (G : Type u) [Group G] [Finite G] :
    Series w G (w.total G) := (series_exists w G).choose_spec

theorem Weight.extension (w : Weight.{u}) [Finite G] [Finite H]
    (hf : Function.Surjective f) : w.total G = w.total f.ker + w.total H := by
  obtain ⟨_,_,a,b,eq⟩ := (w.series G).split f hf
  rw [eq,a.unique (w.series _),b.unique (w.series _)]

theorem Weight.congr (w : Weight.{u}) [Finite G] [Finite H] (e : G ≃* H) :
    w.total G = w.total H :=
  ((w.series G).transport e).unique (w.series H)

end QIso.Factors
