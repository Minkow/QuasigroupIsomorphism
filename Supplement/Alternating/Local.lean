import Supplement.Alternating.Subsets
import Supplement.Alternating.Displacements

/-!
# Faithfulness on proper subsets with seven spare letters

A central element in a local subgroup fixes a nonzero displacement on
the complement. The argument needs no global choice of lifts.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Finset Subgroup Module
universe v
variable {G I D V : Type v} [Group G] [Fintype I] [Field D] [AddCommGroup V]
  {σ : G →* Perm I} {ρ : G →* AddAut V} {S : Finset I} {a b : G}

theorem fixes_closure {K : Set G} {v : V} (t : ∀ g ∈ K, ρ g v = v)
    {x : G} (m : x ∈ Subgroup.closure K) : ρ x v = v := by
  induction m using Subgroup.closure_induction with
  | mem g e => exact t g e
  | one => rw [map_one]; rfl
  | mul g h _ _ s r =>
    rw [map_mul]
    exact (congrArg (ρ g) r).trans s
  | inv g _ s =>
    rw [map_inv]
    exact (congrArg (ρ g).symm s.symm).trans ((ρ g).symm_apply_apply v)

theorem Separate.symm (s : Separate ρ a b) (c : a*b = b*a) : Separate ρ b a := by
  intro v
  have e : ρ b (ρ a v) = ρ a (ρ b v) := by
    change (ρ b * ρ a) v = (ρ a * ρ b) v
    rw [←map_mul,←map_mul,c]
  have r := s v
  rw [map_sub] at r
  rw [map_sub,e]
  exact sub_eq_sub_iff_sub_eq_sub.mp r

namespace Block
variable {B : Block σ D}

def Apart (B : Block σ D) (ρ : G →* AddAut V) : Prop :=
  ∀ {a b}, Disjoint (B.letters a) (B.letters b) → Separate ρ (B.elt a) (B.elt b)

theorem Apart.local_action (s : B.Apart ρ) (ma : a ∈ B.onSet S)
    (d : Disjoint S (B.letters b)) : Separate ρ a (B.elt b) := by
  intro v
  apply fixes_closure (K := B.gens S) _ ma
  rintro _ ⟨g,h,rfl⟩
  exact s (d.mono_left h) v

theorem Apart.reverse_action (s : B.Apart ρ) (ma : a ∈ B.onSet S)
    (d : Disjoint S (B.letters b)) : Separate ρ (B.elt b) a :=
  (s.local_action ma d).symm (B.commute (d.symm.mono_right (B.support ma))).symm

theorem moves (B : Block σ D) (faith : Function.Injective ρ) (g : G) :
    ∃ x : V, ρ (B.elt g) x - x ≠ 0 := by
  by_contra! e
  have t : B.elt g = 1 := faith (by
    rw [map_one]
    exact AddEquiv.ext (fun x => sub_eq_zero.mp (e x)))
  exact B.nontrivial g ((congrArg σ t).trans (map_one _))

theorem Apart.local_injective [Module D V] (s : B.Apart ρ) (h : Cover σ)
    (large : 84 ≤ Fintype.card I) (faith : Function.Injective ρ) (d : Dense ρ D)
    (room : S.card + 7 ≤ Fintype.card I) (ma : a ∈ B.onSet S) (mb : b ∈ B.onSet S)
    (e : σ a = σ b) : a = b := by
  obtain ⟨g,m⟩ := B.position h large (S := Sᶜ) (by rw [card_compl]; omega)
  obtain ⟨x,nx⟩ := B.moves faith g
  have t := (B.onSet S).mul_mem ((B.onSet S).inv_mem ma) mb
  have u : σ (a⁻¹*b) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
  exact inv_mul_eq_one.mp (kernel_free h faith d u nx
    (s.local_action t (subset_compl_iff_disjoint_right.mp m).symm x))

end Block
end QIso.Supplement.Alternating
