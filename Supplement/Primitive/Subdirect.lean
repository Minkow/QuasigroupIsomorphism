import Supplement.Primitive.Stabilizer

/-!
# When the point stabilizer projects onto every factor

Images of the subgroups fixing earlier or later coordinates are
normal in the full projection. They cannot both be full at a
missing coordinate. Their index products therefore charge the
entire order of the factor, without choosing diagonal blocks.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open Finset

theorem normal_projection {H : Subgroup (Fin r → T)}
    (i : Fin r) (h : H.map (Pi.evalMonoidHom (fun _ => T) i) = ⊤)
    (s : Finset (Fin r)) : (projection H s i).Normal := by
  constructor
  rintro _ ⟨y,t,rfl⟩ c
  obtain ⟨g,v,e⟩ := Subgroup.mem_map.mp (h.ge (mem_top c))
  change g i = c at e
  subst c
  refine ⟨g*y*g⁻¹,⟨H.mul_mem (H.mul_mem v t.1) (H.inv_mem v),?_⟩,rfl⟩
  intro j p
  rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,t.2 j p,mul_one,mul_inv_cancel]

variable [IsSimpleGroup T] [Finite T]

theorem subdirect_bound (H : Subgroup (Fin r → T)) (na : Nonabelian T)
    (h : ∀ i, H.map (Pi.evalMonoidHom (fun _ => T) i) = ⊤) (p : ∀ i, ¬ Contained H i) :
    Nat.card T ^ r ≤ H.index ^ 2 := by
  have e (i : Fin r) : Nat.card T ≤ (left H i).index * (right H i).index := by
    have a : (left H i).Normal := normal_projection i (h i) _
    have b : (right H i).Normal := normal_projection i (h i) _
    rcases a.eq_bot_or_eq_top with u|u
    · rw [u,index_bot]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (right H i).index_ne_zero_of_finite)
    have z := b.eq_bot_or_eq_top.resolve_right (fun v => p i (full_both H i na u v))
    rw [z,index_bot]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (left H i).index_ne_zero_of_finite)
  have k := prod_le_prod' (s := univ) (fun i _ => e i)
  simpa only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,left_cost,right_cost,←sq] using k

open MulAction
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal] {q : M →* T} {x : X}

theorem Rows.diagonal [IsPretransitive M X] (D : Rows q x)
    (k : Function.Injective (toPermHom G X)) (u : viewed q x = ⊤) :
    Nat.card T ^ D.r ≤ Nat.card X ^ 2 := by
  rw [←D.degree_eq]
  exact subdirect_bound D.point D.na (fun i => (D.coordinates i).trans u) (D.absent k)

end QIso.Supplement.Primitive
