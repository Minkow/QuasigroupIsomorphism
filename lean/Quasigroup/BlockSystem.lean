import Quasigroup.Visible

/-! Equivariant quotients and the restriction of a block kernel to one
fibre. Transitivity of the specified subgroup is tracked separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup Equiv
namespace QIso.Overlap
variable {G α β : Type*} [Group G] {ρ : G →* Perm α} {R M : Subgroup G}

def Transitive (ρ : G →* Perm α) (R : Subgroup G) :=
  ∀ x y : α, ∃ g ∈ R, ρ g x = y

structure Blocks (ρ : G →* Perm α) (β : Type*) where
  q : α → β
  onto : Function.Surjective q
  act : G →* Perm β
  equiv : ∀ g x, q (ρ g x) = act g (q x)

namespace Blocks
variable (P : Blocks ρ β)
abbrev K := P.act.ker
abbrev Fibre (b : β) := {x | P.q x = b}

theorem transitive (h : Transitive ρ R) : Transitive P.act R := by
  intro b c
  obtain ⟨x,rfl⟩ := P.onto b
  obtain ⟨y,rfl⟩ := P.onto c
  obtain ⟨g,hg,he⟩ := h x y
  exact ⟨g,hg,by rw [← P.equiv,he]⟩

theorem one_fibre (b : β) : Nonempty ↥(P.Fibre b) := by
  obtain ⟨x,hx⟩ := P.onto b
  exact ⟨x,hx⟩

def move (b : β) (g : G) : ↥(P.Fibre b) ≃ ↥(P.Fibre (P.act g b)) where
  toFun x := ⟨ρ g x.val,by
    change P.q _ = _
    rw [P.equiv,show P.q x.val = b from x.property]⟩
  invFun y := ⟨ρ g⁻¹ y.val,by
    change P.q _ = b
    rw [P.equiv,show P.q y.val = P.act g b from y.property,map_inv,Perm.inv_apply_self]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

theorem equal_size (h : Transitive ρ R) (b c : β) : Nonempty (↥(P.Fibre b) ≃ ↥(P.Fibre c)) := by
  obtain ⟨g,_,rfl⟩ := P.transitive h b c
  exact ⟨P.move b g⟩

theorem card_identity (h : Transitive ρ R) (b : β) :
    Nat.card α = Nat.card β * Nat.card ↥(P.Fibre b) := by
  let f (c : β) := Classical.choice (P.equal_size h c b)
  let e := (Equiv.sigmaFiberEquiv P.q).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaEquivProd β ↥(P.Fibre b)))
  rw [← Nat.card_prod]
  exact Nat.card_congr e

theorem split_size [Finite α] (h : Transitive ρ R) (b : β) :
    Real.logb 2 (Nat.card α) =
      Real.logb 2 (Nat.card β) + Real.logb 2 (Nat.card ↥(P.Fibre b)) := by
  letI : Finite β := Finite.of_surjective _ P.onto
  letI : Nonempty β := ⟨b⟩
  letI := P.one_fibre b
  rw [P.card_identity h b,Nat.cast_mul,
    Real.logb_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne']

theorem on_cell (g : P.K) (x : α) : P.q (ρ g.val x) = P.q x := by
  rw [P.equiv,MonoidHom.mem_ker.mp g.property,Perm.one_apply]

def part (b : β) : P.K →* Perm ↥(P.Fibre b) where
  toFun g := (ρ g.val).subtypePerm (fun x => by change P.q (ρ g.val x) = b ↔ P.q x = b; rw [P.on_cell])
  map_one' := Perm.ext fun x => Subtype.ext (by simp)
  map_mul' g k := Perm.ext fun x => Subtype.ext (by simp)

theorem part_val (b : β) (g : P.K) (x : ↥(P.Fibre b)) :
    (P.part b g x).val = ρ g.val x.val := rfl

theorem part_kernel (b : β) (g : P.K) :
    g ∈ (P.part b).ker ↔ ∀ x, P.q x = b → ρ g.val x = x := by
  constructor
  · intro h x eq
    exact congrArg (fun e : Perm ↥(P.Fibre b) => (e ⟨x,eq⟩).val) (MonoidHom.mem_ker.mp h)
  · intro h
    exact MonoidHom.mem_ker.mpr (Perm.ext fun x => Subtype.ext (h _ x.property))

theorem conj_part {b : β} {g : P.K} (fixed : g ∈ (P.part b).ker) (u : G) :
    ∃ k : P.K, k.val = u*g.val*u⁻¹ ∧ k ∈ (P.part (P.act u b)).ker := by
  have h := (inferInstance : P.K.Normal).conj_mem _ g.property u
  refine ⟨⟨_,h⟩,rfl,(P.part_kernel _ _).mpr ?_⟩
  intro x hx
  have he : P.q (ρ u⁻¹ x) = b := by
    rw [P.equiv,hx,map_inv,Perm.inv_apply_self]
  change ρ (u*g.val*u⁻¹) x = _
  rw [map_mul,map_mul,Perm.mul_apply,Perm.mul_apply,
    (P.part_kernel b g).mp fixed _ he,map_inv,Perm.apply_inv_self]

end Blocks

namespace Cells
variable (ρ : G →* Perm α) (M : Subgroup G)

def relation : Setoid α where
  r x y := ∃ g ∈ M, ρ g x = y
  iseqv := {
    refl x := ⟨1,M.one_mem,by simp⟩
    symm := by
      rintro _ _ ⟨g,hg,rfl⟩
      exact ⟨_,M.inv_mem hg,by simp⟩
    trans := by
      rintro _ _ _ ⟨g,hg,rfl⟩ ⟨k,hk,rfl⟩
      exact ⟨_,M.mul_mem hk hg,by simp⟩
  }

abbrev Index := Quotient (relation ρ M)

variable [M.Normal]

def onIndex (u : G) : Index ρ M → Index ρ M :=
  Quotient.map' (ρ u) (by
    rintro a b ⟨g,hg,rfl⟩
    exact ⟨_,(inferInstance : M.Normal).conj_mem _ hg u,by simp⟩)

theorem on_mk (u : G) (x : α) :
    onIndex ρ M u (Quotient.mk (relation ρ M) x) = Quotient.mk _ (ρ u x) := rfl

def action : G →* Perm (Index ρ M) where
  toFun u := {
    toFun := onIndex ρ M u
    invFun := onIndex ρ M u⁻¹
    left_inv := by
      rintro ⟨x⟩
      exact congrArg (Quotient.mk (relation ρ M)) (show ρ u⁻¹ (ρ u x) = x by simp)
    right_inv := by
      rintro ⟨x⟩
      exact congrArg (Quotient.mk (relation ρ M)) (show ρ u (ρ u⁻¹ x) = x by simp)
  }
  map_one' := by
    apply Perm.ext
    rintro ⟨x⟩
    exact congrArg (Quotient.mk (relation ρ M)) (show ρ 1 x = x by simp)
  map_mul' := by
    intro u v
    apply Perm.ext
    rintro ⟨x⟩
    exact congrArg (Quotient.mk (relation ρ M)) (show ρ (u*v) x = ρ u (ρ v x) by simp)

def system : Blocks ρ (Index ρ M) where
  q := Quotient.mk _
  onto := Quotient.mk_surjective
  act := action ρ M
  equiv _ _ := rfl

theorem same (x y : α) :
    (system ρ M).q x = (system ρ M).q y ↔ ∃ g ∈ M, ρ g x = y :=
  ⟨Quotient.exact,@Quotient.sound _ (relation ρ M) x y⟩

theorem inside : M ≤ (system ρ M).K := by
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply Perm.ext
  intro b
  obtain ⟨x,rfl⟩ := (system ρ M).onto b
  rw [← (system ρ M).equiv,Perm.one_apply]
  exact ((same ρ M _ _).mpr ⟨g,hg,rfl⟩).symm

theorem part_transitive (b : Index ρ M) :
    Transitive ((system ρ M).part b) (M.subgroupOf (system ρ M).K) := by
  intro x y
  obtain ⟨g,hg,e⟩ := (same ρ M x.val y.val).mp (x.property.trans y.property.symm)
  exact ⟨⟨g,inside ρ M hg⟩,hg,Subtype.ext e⟩

theorem fewer [Finite α] (visible : ¬ M ≤ ρ.ker) (h : Transitive ρ R) :
    Nat.card (Index ρ M) < Nat.card α := by
  have ne : ∃ g ∈ M, ∃ x, ρ g x ≠ x := by
    by_contra! same
    exact visible (fun g hg => MonoidHom.mem_ker.mpr (Perm.ext (same g hg)))
  obtain ⟨g,hg,x,hx⟩ := ne
  let P := system ρ M
  let b := P.q x
  have v : P.q (ρ g x) = b := P.on_cell ⟨g,inside _ _ hg⟩ x
  letI : Nontrivial ↥(P.Fibre b) := ⟨⟨⟨ρ g x,v⟩,⟨x,rfl⟩,fun e => hx (congrArg Subtype.val e)⟩⟩
  have hc : 1 < Nat.card ↥(P.Fibre b) := Finite.one_lt_card
  letI : Finite (Index ρ M) := Finite.of_surjective _ P.onto
  letI : Nonempty (Index ρ M) := ⟨b⟩
  rw [P.card_identity h b]
  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hc (Nat.card_pos (α := Index ρ M))

end Cells
end QIso.Overlap
