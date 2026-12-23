import Quasigroup.SocleAut

/-!
# Actions on a radical quotient and its socle

A homomorphism onto a radical-free group with soluble kernel kills
every soluble normal subgroup. In particular its kernel is invariant
under all automorphisms. Descent and restriction are proved separately.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Socle
universe u
variable {G K H : Type u} [Group G] [Group K] [Group H]

theorem into_socle (e : MulAut H) {x : H} (hx : x ∈ socle H) :
    e x ∈ socle H := by
  have le : socle H ≤ (socle H).comap e.toMonoidHom := by
    apply selected_le
    intro A ha _
    apply map_le_iff_le_comap.mp
    exact atom_in_socle (ha.project _ e.surjective
      (fun eq => ha.nonzero ((map_eq_bot_iff_of_injective _ e.injective).mp eq)))
  exact le hx

def restrictSocle (H : Type u) [Group H] : MulAut H →* MulAut (socle H) where
  toFun e := {
    toFun x := ⟨e x.val,into_socle e x.property⟩
    invFun x := ⟨e.symm x.val,into_socle e.symm x.property⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.val)
    right_inv x := Subtype.ext (e.apply_symm_apply x.val)
    map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem restrict_inner (h : H) : restrictSocle H (MulAut.conj h) = onSocle H h :=
  MulEquiv.ext fun _ => Subtype.ext rfl

theorem Reduced.invariant (h : Reduced H) (q : K →* H) (onto : Function.Surjective q)
    [IsSolvable q.ker] (e : MulAut K) : q.ker ≤ (q.comp e.toMonoidHom).ker := by
  let f := q.comp e.toMonoidHom
  apply (Subgroup.map_eq_bot_iff _).mp
  apply h _ ((inferInstance : q.ker.Normal).map f (onto.comp e.surjective))
  exact solvable_of_surjective (f.subgroupMap_surjective _)

theorem Reduced.descent (h : Reduced H) (q : K →* H) (onto : Function.Surjective q)
    [IsSolvable q.ker] (ρ : G →* MulAut K) :
    ∃ φ : G →* MulAut H, ∀ g k, φ g (q k) = q (ρ g k) := by
  choose d hd using (fun g => descend (q.comp (ρ g).toMonoidHom) q onto
    (h.invariant q onto _))
  have one (t : H) : d 1 t = t := by
    obtain ⟨k,rfl⟩ := onto t
    rw [hd,map_one]
    rfl
  have mul (a b : G) (t : H) : d (a*b) t = d a (d b t) := by
    obtain ⟨k,rfl⟩ := onto t
    rw [hd,hd]
    change q (ρ (a*b) k) = d a (q (ρ b k))
    rw [hd,map_mul]
    rfl
  let φ : G →* MulAut H := {
    toFun g := {
      toFun := d g
      invFun := d g⁻¹
      left_inv t := by rw [← mul,inv_mul_cancel,one]
      right_inv t := by rw [← mul,mul_inv_cancel,one]
      map_mul' := map_mul _
    }
    map_one' := MulEquiv.ext one
    map_mul' g k := MulEquiv.ext (mul g k)
  }
  exact ⟨φ,fun g k => hd g k⟩

theorem Reduced.conjugation (h : Reduced H) (N : Subgroup G) [N.Normal]
    (q : N →* H) (onto : Function.Surjective q) [IsSolvable q.ker] :
    ∃ ψ : G →* MulAut (socle H), ∀ x : N, ψ x.val = onSocle H (q x) := by
  obtain ⟨φ,r⟩ := h.descent q onto (MulAut.conjNormal (H := N))
  refine ⟨(restrictSocle H).comp φ,fun x => ?_⟩
  have he : φ x.val = MulAut.conj (q x) := by
    apply MulEquiv.ext
    intro y
    obtain ⟨k,rfl⟩ := onto y
    rw [r,MulAut.conjNormal_val,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  rw [MonoidHom.comp_apply,he,restrict_inner]

end QIso.Factors
