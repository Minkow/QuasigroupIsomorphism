import Quasigroup.CliffordRow

/-! A quasisimple normal subgroup with a small central and outer contribution is contained in every normal subgroup above that contribution. One noncentral element suffices to attain the minimum. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallMove
open Subgroup Moving
universe u v w
variable {G : Type u} [Group G] {N C : Subgroup G} {r m : ℕ}

theorem contains (q : Quasi N) (n : C.Normal) {x : N} (hx : (x:G) ∈ C)
    (nc : x ∉ center N) : N ≤ C := by
  have h : C.comap N.subtype = ⊤ := q.generate (n.comap _) hx nc
  intro y hy
  exact (show (⟨y,hy⟩ : N) ∈ C.comap N.subtype from h.ge (mem_top _))

theorem span [N.Normal] (q : Quasi N) {x : N} (nc : x ∉ center N) :
    normalClosure ({(x:G)} : Set G) = N :=
  le_antisymm (normalClosure_le_normal (Set.singleton_subset_iff.mpr x.property))
    (contains q normalClosure_normal (subset_normalClosure (by simp)) nc)

variable [Finite G] [N.Normal]

theorem under (q : Quasi N) (n : C.Normal) (miss : ¬ N ≤ C) :
    Nat.card C ≤ Nat.card (center N) * N.index := by
  let f := (QuotientGroup.mk' N).comp C.subtype
  have inN (x : f.ker) : (x.val:G) ∈ N :=
    (QuotientGroup.eq_one_iff _).mp (MonoidHom.mem_ker.mp x.property)
  let i : f.ker → center N := fun x => ⟨⟨x.val,inN x⟩,by
    by_contra nc
    exact miss (contains q n x.val.property nc)⟩
  have hi : Function.Injective i := by
    intro x y e
    exact Subtype.ext (Subtype.ext (congrArg (fun z : center N => (z.val:G)) e))
  rw [← f.ker.card_mul_index, index_ker, index_eq_card N]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective _ hi) f.range.card_le_card_group

theorem minimum (q : Quasi N) (n : C.Normal)
    (cap : Nat.card (center N)*N.index ≤ r) (large : r < Nat.card C) : N ≤ C := by
  by_contra miss
  exact large.not_ge ((under q n miss).trans cap)

theorem identified (q : Quasi N) (n : C.Normal)
    (cap : Nat.card (center N)*N.index ≤ r) (large : r < Nat.card C)
    (price : Nat.card C ≤ Nat.card N) : C = N :=
  (Subgroup.eq_of_le_of_card_ge (minimum q n cap large) price).symm

end QIso.SmallMove

