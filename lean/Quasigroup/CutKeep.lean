import Quasigroup.CutProduct

/-! Discarding specified coordinates of a direct product means passing to the kernel of those projections. Its index is exactly the product of the discarded group orders, even at the empty endpoints. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {I : Type w} [Fintype I] (X : I → Type u) [∀ i, Group (X i)]
namespace Section
variable (J : Finset I)

def select : (∀ i, X i) →* ∀ j : J, X j.val where
  toFun x j := x j.val
  map_one' := rfl
  map_mul' _ _ := rfl

def insert (x : ∀ j : J, X j.val) (i : I) : X i := if h : i ∈ J then x ⟨i,h⟩ else 1

omit [Fintype I] in
theorem project (x : ∀ j : J, X j.val) : select X J (insert X J x) = x := by
  funext i
  change insert X J x i.val = _
  exact dif_pos i.property

def keepMap : (select X Jᶜ).ker →* ∀ j : J, X j.val :=
  (select X J).comp (select X Jᶜ).ker.subtype

theorem keep_full : Function.Bijective (keepMap X J) := by
  constructor
  · intro x y eq
    apply Subtype.ext
    funext i
    by_cases m : i ∈ J
    · exact congrFun eq ⟨i,m⟩
    exact (congrFun (MonoidHom.mem_ker.mp x.property) ⟨i,Finset.mem_compl.mpr m⟩).trans
      (congrFun (MonoidHom.mem_ker.mp y.property) ⟨i,Finset.mem_compl.mpr m⟩).symm
  intro x
  have h : insert X J x ∈ (select X Jᶜ).ker := by
    apply MonoidHom.mem_ker.mpr
    funext i
    change insert X J x i.val = 1
    exact dif_neg (Finset.mem_compl.mp i.property)
  exact ⟨⟨_,h⟩,project X J x⟩

def keep : Section (∀ i, X i) (∀ j : J, X j.val) where
  domain := (select X Jᶜ).ker
  map := keepMap X J
  onto := (keep_full X J).2
  small := by
    rw [(MonoidHom.ker_eq_bot_iff _).mpr (keep_full X J).1]
    infer_instance

theorem keep_cost [∀ i, Finite (X i)] :
    (keep X J).domain.index = ∏ i ∈ Jᶜ, Nat.card (X i) := by
  have s : Function.Surjective (select X Jᶜ) := fun x => ⟨_,project X Jᶜ x⟩
  change (select X Jᶜ).ker.index = _
  rw [index_ker,MonoidHom.range_eq_top.mpr s,card_top,Nat.card_pi,
    Finset.prod_subtype Jᶜ (fun i => Iff.rfl) (fun i => Nat.card (X i))]

end Section

end QIso.Cut

