import Quasigroup.LinearBlocks

/-!
# Restriction to a block stabilizer

A nonzero invariant subspace on a block would contain a supported
vector. Requiring every translate to read in that subspace gives a
nonzero invariant subspace of the original group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.DirectBlocks
open Subgroup Finset Equiv
universe u
variable {E : Type u} [Group E] {H : Subgroup (MulAut E)} (D : DirectBlocks H)

theorem carry_zero (g : H) (i : D.I) (x : E) (zero : D.rep x i = 1) :
    D.rep (g.val x) (D.perm g i) = 1 := by
  have h := D.tracks g i x 1 (by rw [map_one,Pi.one_apply,zero])
  rwa [map_one,map_one,Pi.one_apply] at h

theorem local_irreducible (irr : Irreducible H) (i : D.I) :
    Irreducible (D.action i).range := by
  intro W stable
  by_cases hz : W = ⊥
  · exact .inl hz
  right
  let A := ⨅ g : H, W.comap ((D.coord i).comp g.val.toMonoidHom)
  have mem (x : E) : x ∈ A ↔ ∀ g : H, D.rep (g.val x) i ∈ W := Subgroup.mem_iInf
  have inv : Stable H A := fun g _ hx => (mem _).mpr (fun k => (mem _).mp hx (k*g))
  have ne : A ≠ ⊥ := by
    obtain ⟨w,hw⟩ := ne_bot_iff_exists_ne_one.mp hz
    let x := D.unit i w.val
    have inA : x ∈ A := by
      apply (mem _).mpr
      intro g
      by_cases fix : D.perm g i = i
      · let t : D.atBlock i := ⟨g,fix⟩
        have h : D.rep (g.val x) i = D.action i t w.val := by
          rw [← D.read_unit i w.val] -- only the argument of the action is needed
          exact (D.action_val i t _).symm
        rw [h]
        exact stable ((D.action i).rangeRestrict t) _ w.property
      · have off : (D.perm g)⁻¹ i ≠ i := fun e => fix
          (by simpa using (congrArg (D.perm g) e).symm)
        have z := D.carry_zero g _ x (D.off_unit i _ w.val off)
        rw [Perm.apply_inv_self] at z
        exact z.symm ▸ W.one_mem
    intro zero
    rw [zero,mem_bot] at inA
    apply hw
    apply Subtype.ext
    have e : D.rep x i = w.val := D.read_unit _ _
    rw [inA,map_one,Pi.one_apply] at e
    exact e.symm
  have full := (irr A inv).resolve_left ne
  apply top_unique
  intro t _
  have hall : D.unit i t ∈ A := by rw [full]; trivial
  exact D.read_unit i t ▸ (mem _).mp hall 1

theorem local_charge {w : Weight.{u}} (pos : w.Positive) (i : D.I) :
    w.total (D.part i).range ≤ w.total (D.action i).range := by
  let N := D.perm.ker.subgroupOf (D.atBlock i)
  have h := Weight.projected pos (D.action i) N
  have e : (D.part i).range = ((D.action i).comp N.subtype).range := by
    apply le_antisymm
    · rintro _ ⟨g,rfl⟩
      exact ⟨⟨inclusion (D.core_le i) g,g.property⟩,rfl⟩
    · rintro _ ⟨g,rfl⟩
      exact ⟨⟨g.val.val,g.property⟩,rfl⟩
  exact (le_of_eq (w.congr (MulEquiv.subgroupCongr e))).trans h

theorem smaller [Finite E] (i : D.I) : Nat.card (D.V i) < Nat.card E := by
  letI := Fintype.ofFinite E
  letI := Fintype.ofFinite (D.V i)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective _ (D.onto i)
  intro inj
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨x,hx⟩ := exists_ne (1 : D.V j)
  have z : D.unit j x = 1 :=
    inj ((D.off_unit j i x (Ne.symm ne)).trans (map_one _).symm)
  have e := D.read_unit j x
  rw [z,map_one,Pi.one_apply] at e
  exact hx e.symm

theorem size (D : DirectBlocks H) : bits E = ∑ i, bits (D.V i) := by
  unfold bits
  rw [Nat.card_congr D.rep.toEquiv,Nat.card_pi,Nat.cast_prod]
  exact Real.logb_prod _ _ (fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne')

end QIso.Factors.DirectBlocks
