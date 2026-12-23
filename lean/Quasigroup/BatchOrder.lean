import Quasigroup.LocalRoots
import Quasigroup.IndependentProduct

/-! Each batch kernel has at most one element per assignment of the
additional generators. Absent or invalid assignments cost nothing
in this order bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Equiv Active Finset
universe u v w t
variable {α G : Type u} [Group G] {P : Table α} {V : Family P}
    {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}

namespace Base
variable (U : Base V G)

variable (c : Paint α arity τ)

variable [Fintype α] {k n : ℕ}

omit [Fintype α] in
theorem row_block (x : α) :
    V.row {V.label x} = (↑V.H.S : Set α) ∪ block V.E x := by
  ext y
  rw [in_scope,mem_singleton,eq_comm (a := V.label y),V.eq_name]
  rfl

omit [Fintype α] in
theorem determined (i : V.Names) (X : Set α) (sub : X ⊆ V.row {i})
    (cover : V.row {i} ⊆ P.gen (↑V.H.S ∪ X))
    (g h : (U.base c).ker) (e : Set.EqOn (U.point c g.val) (U.point c h.val) X) :
    U.evaluate c i g = U.evaluate c i h := by
  obtain ⟨f,t,a,_⟩ := U.checked c g.val i
  obtain ⟨l,u,b,_⟩ := U.checked c h.val i
  have src : (↑V.H.S : Set α) ∪ X ⊆ V.row {i} := Set.union_subset (V.old _) sub
  have same : Set.EqOn f l (↑V.H.S ∪ X) := by
    intro x hx
    rw [a (src hx),b (src hx)]
    rcases hx with hx|hx
    · exact (U.old_fixed c g _ hx).trans (U.old_fixed c h _ hx).symm
    exact e hx
  rw [(U.valid c g.val).maps,MonoidHom.mem_ker.mp g.property,map_one,Perm.one_apply] at t
  rw [(U.valid c h.val).maps,MonoidHom.mem_ker.mp h.property,map_one,Perm.one_apply] at u
  have full := forced t u src same
  apply Equiv.ext
  intro z
  have hz : z.val ∈ V.row {i} := Or.inr (mem_singleton.mpr z.property)
  exact Subtype.ext ((a hz).symm.trans ((full (cover hz)).trans (b hz)))

theorem slot_bound (i : V.Names) (small : (P.gen (V.row {i})).ncard ≤ 2^k*V.H.S.card)
    (limit : Fintype.card α ≤ n) : Nat.card (U.slot c i) ≤ n^k := by
  letI : Nonempty α := ⟨V.H.present.choose⟩
  obtain ⟨R,sub,cover,cost⟩ := P.few_roots V.H.S V.H.present _ (V.old _) small
  rw [coe_union] at cover
  choose f hf using (U.evaluate c i).rangeRestrict_surjective
  let data := fun (x : U.slot c i) (t : ↥R) => U.point c (f x).val t.val
  have inj : Function.Injective data := by
    intro x y eq
    have agree : Set.EqOn (U.point c (f x).val) (U.point c (f y).val) ↑R :=
      fun z hz => congrFun eq ⟨z,hz⟩
    exact (hf x).symm.trans ((show (U.evaluate c i).rangeRestrict (f x) =
      (U.evaluate c i).rangeRestrict (f y) from Subtype.ext
        (U.determined c i _ sub cover _ _ agree)).trans (hf y))
  have b := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := α),Nat.card_eq_fintype_card (α := ↥R),
    Fintype.card_coe] at b
  exact b.trans ((Nat.pow_le_pow_left limit _).trans
    (Nat.pow_le_pow_right (Fintype.card_pos.trans_le limit) cost))

theorem order (small : ∀ x, Small P ↑V.H.S V.E (2^k*V.H.S.card) x)
    (limit : Fintype.card α ≤ n) (i : V.Names) : Nat.card (U.slot c i) ≤ n^k := by
  obtain ⟨x,e⟩ := Quotient.mk_surjective i
  rw [← e]
  exact U.slot_bound c _ (by rw [show _ = _ from row_block (V := V) x]; exact small x) limit

end Base
end QIso.Glue.Family
