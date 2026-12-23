import Supplement.MovePair
import Supplement.SmallGeneration
import Supplement.CommutingCopies

/-!
# Perfection of the derived group of a large classical isometry group

Move one small generator off the other. Move a copy of the other
off both the first generator and its copy. The commutator of the
original pair is unchanged when the commuting copies are cancelled.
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

theorem conjugate_small (m : Small g.val) (a : fullGroup O) : Small (a*g*a⁻¹).val := by
  obtain ⟨u,v,s⟩ := m
  exact ⟨a.val u,a.val v,plane_image s a (Submodule.mem_sup_left (mem_span_singleton_self _))
    (Submodule.mem_sup_right (mem_span_singleton_self _))⟩

variable [Finite K] [Finite V]

theorem displace (high : 35 < finrank K V) (m : Small g.val)
    (h k : fullGroup O) (n : Small h.val) (r : Small k.val) :
    ∃ b : fullGroup O, Commute (b*g*b⁻¹) h ∧ Commute (b*g*b⁻¹) k := by
  obtain ⟨u,v,s⟩ := m
  obtain ⟨x,y,t⟩ := n
  obtain ⟨z,w,d⟩ := r
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let U := plane K x y ⊔ plane K z w
  have bound : finrank K U ≤ 12 := by
    have l := (finrank_add_le_finrank_add_finrank (plane K x y) (plane K z w)).trans
      (Nat.add_le_add (plane_size K x y) (plane_size K z w))
    exact l.trans (by decide)
  obtain ⟨e,he,hu,hv⟩ := relocate_two O high bound u v
  let b : fullGroup O := ⟨e,he⟩
  have p := plane_image s b (W := perp O.B U) hu hv
  exact ⟨b,commute _ _ (fun l i => p l _ (Submodule.mem_sup_left (t i))),
    commute _ _ (fun l i => p l _ (Submodule.mem_sup_right (d i)))⟩

theorem perfect (O : Model K V) (high : 35 < finrank K V) :
    Perfect (⊤ : Subgroup (⁅fullGroup O,fullGroup O⁆ : Subgroup _)) := by
  apply perfect_derived_subgroup
  apply perfect_derived (generates O)
  intro g m h n
  obtain ⟨a,t,_⟩ := displace (g := g) high m h h n n
  obtain ⟨b,k,l⟩ := displace (g := h) high n g (a*g*a⁻¹) m (conjugate_small (g := g) m a)
  exact commutator_from_copies g h a b t k l

end QIso.Supplement.Isometry
