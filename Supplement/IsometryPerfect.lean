import Supplement.MovePair
import Supplement.SmallGeneration
import Supplement.CommutingCopies

/-!
# Perfection of the derived group of a large classical isometry group

A rank-one change commuted with any isometry has displacement rank
at most two. This permits a fresh copy for each step of a transport.
No step has to avoid two support planes at once.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar Separation
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {g : fullGroup O}

theorem plane_image {u v : V} (s : ∀ z, delta g.val z ∈ plane K u v)
    (a : fullGroup O) {W : Submodule K V} (h : a.val u ∈ W) (k : a.val v ∈ W) :
    ∀ z, delta (a*g*a⁻¹).val z ∈ W := by
  intro z
  obtain ⟨t,rfl⟩ := a.val.surjective z
  have e : delta (a*g*a⁻¹).val (a.val t) = a.val (delta g.val t) := by
    change a.val (g.val (a.val.symm (a.val t))) - a.val t = a.val (g.val t-t)
    rw [a.val.symm_apply_apply,map_sub]
  rw [e]
  obtain ⟨x,hx,y,hy,t⟩ := Submodule.mem_sup.mp (s t)
  obtain ⟨b,rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  rw [←t,map_add,map_smul,map_smul]
  exact W.add_mem (W.smul_mem b h) (W.smul_mem c k)

theorem plane_size [Finite V] (K : Type v) [Field K] [Module K V] (u v : V) :
    finrank K (plane K u v) ≤ 2 := (grow (K ∙ u) v).trans (Nat.add_le_add_right (size_line K u) 1)

theorem step_small {a : fullGroup O} (h : Step O a) (x : fullGroup O) :
    Small ⁅a,x⁆.val := by
  obtain ⟨u,s⟩ := h
  refine ⟨u,x.val u,fun z => ?_⟩
  obtain ⟨w,rfl⟩ := x.val.surjective z
  obtain ⟨t,rfl⟩ := a.val.surjective w
  rw [delta_apply,commutatorElement_def]
  change a.val (x.val (a.val.symm (x.val.symm (x.val (a.val t))))) - x.val (a.val t) ∈ _
  rw [x.val.symm_apply_apply,a.val.symm_apply_apply]
  refine Submodule.mem_sup.mpr ⟨_,s (x.val t),x.val t - x.val (a.val t),?_,by abel⟩
  obtain ⟨c,e⟩ := mem_span_singleton.mp (s t)
  exact mem_span_singleton.mpr ⟨-c,by rw [neg_smul,←map_smul,e,map_sub,neg_sub]⟩

variable [Finite K] [Finite V]

theorem displace (high : 9 ≤ finrank K V) (m : Small g.val)
    (h : fullGroup O) (n : Small h.val) :
    ∃ b : fullGroup O, b ∈ steps O ∧ Commute (b*g*b⁻¹) h := by
  obtain ⟨u,v,s⟩ := m
  obtain ⟨x,y,t⟩ := n
  obtain ⟨b,hb,hu,hv⟩ := relocate_steps O high (U := plane K x y)
    (by have := plane_size K x y; omega) u v
  have p := plane_image s b (W := perp O.B (plane K x y)) hu hv
  exact ⟨b,hb,commute _ _ (fun l i => p l _ (t i))⟩

theorem perfect (O : Model K V) (high : 9 ≤ finrank K V) :
    Perfect (⊤ : Subgroup (⁅fullGroup O,fullGroup O⁆ : Subgroup _)) := by
  apply perfect_derived_subgroup
  apply perfect_derived (generates O)
  intro g m h n
  obtain ⟨a,t,e⟩ := displace (g := g) high m h n
  refine commutator_along_steps (s := {r | Step O r}) h ?_ t g e
  intro b hb x
  obtain ⟨c,_,l⟩ := displace (g := h) high n ⁅b,x⁆ (step_small hb x)
  exact commutator_with_copy
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top b) (Subgroup.mem_top x)) h c l

end QIso.Supplement.Isometry
