import Supplement.Primitive.Local
import Supplement.Primitive.Subdirect

/-!
# Conjugation on the diagonal point stabilizer

When every projection is full, a point stabilizer is detected by
its permutation of the factors and its automorphism of the
stabilizer in the minimal normal subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal]
variable {q : M →* T} {x : X}

def restrictConj (M : Subgroup G) [M.Normal] (x : X) :
    stabilizer G x →* MulAut (stabilizer M x) where
  toFun g := {
    toFun a := ⟨_,conj_fixes (mem_stabilizer_iff.mp g.property) a.property⟩
    invFun a := ⟨_,conj_fixes (mem_stabilizer_iff.mp (g⁻¹).property) a.property⟩
    left_inv a := Subtype.ext (by
      change conjugate M g.val⁻¹ (conjugate M g.val a.val) = _
      rw [map_inv,MulAut.inv_apply_self])
    right_inv a := Subtype.ext (by
      change conjugate M g.val (conjugate M g.val⁻¹ a.val) = _
      rw [map_inv,MulAut.apply_inv_self])
    map_mul' a b := Subtype.ext (map_mul _ a.val b.val)
  }
  map_one' := by
    apply MulEquiv.ext
    intro a
    exact Subtype.ext (DFunLike.congr_fun (map_one (conjugate M)) a.val)
  map_mul' a b := by
    apply MulEquiv.ext
    intro c
    exact Subtype.ext (DFunLike.congr_fun (map_mul (conjugate M) a.val b.val) c.val)

namespace Rows
variable (D : Rows q x) [IsSimpleGroup T]

include D in
omit [IsSimpleGroup T] in
theorem full_nonabelian (u : viewed q x = ⊤) : Nonabelian (stabilizer M x) := by
  obtain ⟨a,b,h⟩ := D.na
  obtain ⟨c,k,rfl⟩ := Subgroup.mem_map.mp (show a ∈ (stabilizer M x).map q from u.ge (mem_top _))
  obtain ⟨d,l,rfl⟩ := Subgroup.mem_map.mp (show b ∈ (stabilizer M x).map q from u.ge (mem_top _))
  exact ⟨⟨c,k⟩,⟨d,l⟩,fun e => h (by
    rw [←map_mul,←map_mul,show c*d = d*c from congrArg Subtype.val e])⟩

theorem point_injective (faith : Function.Injective (conjugate M)) (u : viewed q x = ⊤) :
    Function.Injective ((D.shuffle.comp (stabilizer G x).subtype).prod (restrictConj M x)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro g k
  have e := MonoidHom.mem_ker.mp k
  have h : g.val ∈ D.shuffle.ker := MonoidHom.mem_ker.mpr (congrArg Prod.fst e)
  have r : restrictConj M x g = 1 := congrArg Prod.snd e
  have t : (⟨g.val,h⟩ : D.shuffle.ker) = 1 := by
    apply D.detects faith
    funext i
    change D.act i ⟨g.val,h⟩ = D.act i 1
    rw [map_one]
    apply MulEquiv.ext
    intro a
    obtain ⟨y,m,rfl⟩ := Subgroup.mem_map.mp (show a ∈ (stabilizer M x).map (D.f i) from
      (D.projection i).symm ▸ u.ge (mem_top _))
    have v : conjugate M g.val y = y :=
      congrArg (fun y : stabilizer M x => y.val) (DFunLike.congr_fun r (⟨y,m⟩ : stabilizer M x))
    rw [D.act_apply,v,MulAut.one_apply]
  exact mem_bot.mpr (Subtype.ext (congrArg (fun a : D.shuffle.ker => a.val) t))

theorem point_order [Finite G] [IsPretransitive G X] (faith : Function.Injective (conjugate M))
    (u : viewed q x = ⊤) : Nat.card G ≤
      D.r.factorial * Nat.card (MulAut (stabilizer M x)) * Nat.card X := by
  have h := Nat.card_le_card_of_injective _ (D.point_injective faith u)
  rw [Nat.card_prod,Nat.card_perm,Nat.card_fin] at h
  rw [←(stabilizer G x).card_mul_index,index_stabilizer,orbit_eq_univ,Set.ncard_univ]
  exact Nat.mul_le_mul_right _ h

include D in
theorem point_size [Finite X] [Nonempty X] [IsPretransitive M X]
    (h : Nat.card T ^ D.r ≤ Nat.card X ^ 2) : Nat.card (stabilizer M x) ≤ Nat.card X := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := X))
  have v := (stabilizer M x).card_mul_index
  rw [index_stabilizer,orbit_eq_univ,Set.ncard_univ,Nat.card_congr D.split.toEquiv,
    Nat.card_fun,Nat.card_fin] at v
  rw [v]
  exact h.trans_eq (sq _)

end Rows

end QIso.Supplement.Primitive
