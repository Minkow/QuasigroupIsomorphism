import Quasigroup.SolubleSize

/-! Apply the weight argument inside a subgroup whose center is
the current free kernel. This makes enumeration safe before finding an atom. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

abbrev middle (L : Subgroup G) := L ⊓ cent L

theorem middle_ab (L : Subgroup G) : middle L ≤ cent (middle L) :=
  inf_le_right.trans (centralizer_le (show (↑(middle L) : Set G) ⊆ ↑L from inf_le_left))

theorem commuting (h : Z ≤ cent Z) : ∀ x y : Z, x*y = y*x :=
  fun x y => Subtype.ext (mem_centralizer_iff.mp (h y.property) _ x.property)

theorem before_enum [Finite Q] [Finite M] [Nontrivial M] (sur : Function.Surjective π)
    (free : FreeOn ρ π.ker) (low : π.ker ≤ middle L) (upper : middle L ≤ π.ker)
    (ab : L.map π ≤ cent (L.map π)) (size : Small M p a) :
    Nat.card (L.map π) ≤ a*a := by
  have h : π.ker ≤ cent π.ker :=
    (low.trans inf_le_right).trans (centralizer_le (low.trans inf_le_left : π.ker ≤ L))
  have c : ∀ x : L, ∀ z : π.ker, Commute x.val z.val :=
    fun x z => mem_centralizer_iff.mp (low z.property).2 _ x.property
  have m : ∀ t : L.map π, ∀ x ∈ L, π x * t.val = t.val * π x :=
    fun t _ hx => mem_centralizer_iff.mp (ab t.property) _ (mem_map_of_mem _ hx)
  refine residual (commuting h) c free π rfl sur _ m ?_ size
  rw [comap_map_eq_self (low.trans inf_le_left),inf_comm]
  exact upper

theorem map_size [Finite G] (π : G →* Q) (L : Subgroup G) :
    Nat.card L ≤ Nat.card π.ker * Nat.card (L.map π) := by
  let f := π.comp L.subtype
  have e : f.range = L.map π := by
    rw [MonoidHom.range_comp,range_subtype]
  have le : Nat.card f.ker ≤ Nat.card π.ker := by
    let g : f.ker → π.ker := fun x => ⟨x.val.val,x.property⟩
    exact Nat.card_le_card_of_injective g fun _ _ t =>
      Subtype.ext (Subtype.ext (congrArg (fun z : π.ker => (z.val : G)) t))
  rw [←f.ker.card_mul_index,index_ker,e]
  exact Nat.mul_le_mul_right _ le

end QIso.Soluble.Search
