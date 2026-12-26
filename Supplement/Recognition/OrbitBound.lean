import Supplement.Recognition.PointAction

/-!
# Reading an index along pointwise stabilizers

Relative indices compare the two orbits at one vector. The
subgroup preserving the singular space need not be normal.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

theorem index_rigid {G : Type u} [Group G] [Finite G] {A B : Subgroup G}
    (l : A ≤ B) (d : A.index ≤ B.index) : A = B := by
  apply Subgroup.eq_of_le_of_card_ge l
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A.index by
    rw [Subgroup.index_eq_card]
    exact Nat.card_pos)
  exact (Nat.mul_le_mul_right _ d).trans (by rw [B.index_mul_card,A.index_mul_card])

variable {T : Subgroup (V ≃ₗ[K] V)} {A : Subgroup T} {U W : Submodule K V} {x : V}


theorem larger {L : Submodule K V} (e : L ≤ U) (d : finrank K L < finrank K U) :
    ∃ x ∈ U, x ∉ L := by
  have t : L < U := lt_of_le_of_ne e (fun h => d.ne (congrArg (fun A : Submodule K V => finrank K A) h))
  exact SetLike.exists_of_lt t

def fixing (T : Subgroup (V ≃ₗ[K] V)) (W : Submodule K V) : Subgroup T where
  carrier := {g | ∀ w ∈ W, g.val w = w}
  one_mem' := fun _ _ => rfl
  mul_mem' {g _} a b w m := (congrArg g.val (b w m)).trans (a w m)
  inv_mem' {g} a w m := g.val.symm_apply_eq.mpr (a w m).symm

theorem fixing_zero (T : Subgroup (V ≃ₗ[K] V)) : fixing T ⊥ = ⊤ := by
  apply top_unique
  intro g _ w m
  rw [mem_bot] at m
  rw [m,map_zero]

theorem fixing_add (T : Subgroup (V ≃ₗ[K] V)) (W : Submodule K V) (x : V) :
    fixing T (W ⊔ K ∙ x) = MulAction.stabilizer T x ⊓ fixing T W := by
  ext g
  constructor
  · exact fun h => ⟨h x (Submodule.mem_sup_right (mem_span_singleton_self _)),
      fun v m => h v (Submodule.mem_sup_left m)⟩
  rintro ⟨a,b⟩ y m
  obtain ⟨v,h,z,l,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp l
  change g.val x = x at a
  rw [map_add,map_smul,b v h,a]

def images (S : Subgroup T) (x : V) : Set V :=
  {y | ∃ g : S, g.val.val x = y}

theorem orbit_card (S : Subgroup T) (x : V) :
    Nat.card (images S x) = (MulAction.stabilizer T x).relIndex S :=
  (Nat.card_congr (MulAction.orbitEquivQuotientStabilizer S x)).trans
    (Subgroup.index_eq_card _).symm

theorem fixing_index (A : Subgroup T) (W : Submodule K V) (x : V) :
    A.relIndex (fixing T (W ⊔ K ∙ x)) * Nat.card (images (fixing T W) x) =
    Nat.card (images (A ⊓ fixing T W : Subgroup T) x) * A.relIndex (fixing T W) := by
  rw [fixing_add,orbit_card,orbit_card,Subgroup.relIndex_inf_mul_relIndex,
    Subgroup.relIndex_inf_mul_relIndex,inf_comm A]

theorem restricted [Finite V] (s : Preserves A U) (l : W ≤ U) (m : x ∈ U) (n : x ∉ W) :
    Nat.card (images (A ⊓ fixing T W : Subgroup T) x) + Nat.card W ≤ Nat.card U := by
  let B := A ⊓ fixing T W
  have k : images B x ≤ (U : Set V) := by
    rintro _ ⟨g,rfl⟩
    exact s g.val g.property.1 x m
  have q (y : V) (a : y ∈ images B x) (b : y ∈ W) : False := by
    obtain ⟨g,rfl⟩ := a
    have e := g.property.2 _ b
    exact n ((g.val.val.injective (show g.val.val (g.val.val x) = g.val.val x from e)) ▸ b)
  let f : images B x ⊕ W → U := Sum.elim (fun y => ⟨y.val,k y.property⟩)
    (fun z => ⟨z.val,l z.property⟩)
  have i : Function.Injective f := by
    rintro (a|a) (b|b) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun u : U => u.val) e))
    · exact (q a.val a.property ((show a.val = b.val from congrArg Subtype.val e).symm ▸
        b.property)).elim
    · exact (q b.val b.property ((show b.val = a.val from congrArg Subtype.val e.symm).symm ▸
        a.property)).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg (fun u : U => u.val) e))
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective f i

end QIso.Supplement.Recognition
