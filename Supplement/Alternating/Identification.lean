import Supplement.SmallBase

/-!
# What a permutation constituent implies about the group

For compatibility with the broader small-base alternative, we also
prove the converse identification needed in the nonalternating case.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Subgroup Module Moving
universe v
variable {G D V : Type v} [Group G] [Field D] [AddCommGroup V] [Module D V]
  {ρ : G →* AddAut V}

theorem PermutationConstituent.alternating (p : PermutationConstituent D ρ)
    (q : Quasi G) (faith : Function.Injective ρ) (dim : 35 < finrank D V) :
    ∃ l, Factors.Alternating (G ⧸ center G) l := by
  obtain ⟨I,_,σ,U,π,s⟩ := p
  have ker : σ.ker ≤ center G := by
    intro g hg
    have e := MonoidHom.mem_ker.mp hg
    have eq : g = 1 := by
      apply faith
      rw [map_one]
      apply AddEquiv.ext
      intro v
      obtain ⟨x,rfl⟩ := s.onto v
      obtain ⟨y,m,t⟩ := s.act g x
      have u : y = x := by
        apply Subtype.ext
        funext i
        rw [m,e]
        rfl
      rw [←t,u]
      rfl
    rw [eq]
    exact (center G).one_mem
  let f := Perm.sign.comp σ
  have sign : (⊤ : Subgroup G) ≤ f.ker := by
    rw [←q.perfect]
    apply commutator_le.mpr
    intro x _ y _
    rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_def,mul_comm (f x) (f y),
      mul_inv_cancel_right,mul_inv_cancel]
  have range : σ.range = alternatingGroup I := by
    apply le_antisymm _ s.even
    rintro _ ⟨g,rfl⟩
    exact Perm.mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp (sign (mem_top g)))
  have centerEq : center G = σ.ker := by
    refine le_antisymm ?_ ker
    intro z hz
    have m : σ z ∈ alternatingGroup I := by rw [←range]; exact ⟨z,rfl⟩
    have cent : (⟨σ z,m⟩ : alternatingGroup I) ∈ center (alternatingGroup I) := by
      apply mem_center_iff.mpr
      intro t
      obtain ⟨g,e⟩ := s.even t.property
      apply Subtype.ext
      change t.val * σ z = σ z * t.val
      rw [←e,←map_mul,←map_mul,mem_center_iff.mp hz]
    rw [alternatingGroup.center_eq_bot
      (by rw [Nat.card_eq_fintype_card]; have := s.letters dim; omega),mem_bot] at cent
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val cent)
  let e := (QuotientGroup.quotientMulEquivOfEq centerEq).trans
    ((QuotientGroup.quotientKerEquivRange σ).trans (MulEquiv.subgroupCongr range))
  exact ⟨Fintype.card I,s.letters dim,⟨e.trans (Fintype.equivFin I).altCongrHom⟩⟩

end QIso.Supplement
