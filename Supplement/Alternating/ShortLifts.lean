import Supplement.Alternating.Local

/-!
# Comparing lifts of one ordered block

Every placement admits a representative supported on at most sixteen
letters. The comparison with a generator leaves at least seven letters
unused. Thus a relation between short representatives is already
detected by a faithful local action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating.Block
open Equiv Finset Subgroup
universe v
variable {G I D V : Type v} [Group G] [Fintype I] [Field D] [AddCommGroup V] [Module D V]
  {σ : G →* Perm I} {ρ : G →* AddAut V} {S : Finset I} {a b x : G} {B : Block σ D}

def Short (B : Block σ D) (g : G) : Prop :=
  ∃ T : Finset I, T.card ≤ 16 ∧ g ∈ B.onSet T

def Fixes (B : Block σ D) (g : G) : Prop :=
  ∀ i ∈ B.A, σ g i = i

def Transfers (B : Block σ D) (g : G) : Prop :=
  ∀ a b, B.Short a → B.Short b → B.Fixes (b⁻¹*g*a) → b⁻¹*g*a ∈ B.onSet B.Aᶜ

theorem short_one (B : Block σ D) : B.Short 1 :=
  ⟨∅,by simp,(B.onSet _).one_mem⟩

theorem representative (B : Block σ D) (h : Cover σ) (large : 84 ≤ Fintype.card I) (g : G) :
    ∃ t : G, B.Short t ∧ B.Fixes (t⁻¹*g) := by
  obtain ⟨a,e,s⟩ := h.matching (fun i : B.A => i.val) (fun i => σ g i.val)
    Subtype.val_injective ((σ g).injective.comp Subtype.val_injective)
    (by rw [Fintype.card_coe,B.size]; omega)
  rw [Fintype.card_coe,B.size] at s
  obtain ⟨S,l,n⟩ := exists_superset_card_eq (s := (σ a).support) (n := 16)
    (by omega) (by omega)
  obtain ⟨t,m,u⟩ := B.full h large (by omega : 7 ≤ S.card) l
  refine ⟨t,⟨S,n.le,m⟩,fun i z => ?_⟩
  rw [map_mul,map_inv,u,Perm.mul_apply,←show σ a i = σ g i from e ⟨i,z⟩,Perm.inv_apply_self]

theorem Apart.off_block (s : B.Apart ρ) (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (faith : Function.Injective ρ) (d : Dense ρ D)
    (size : S.card ≤ 48) (m : x ∈ B.onSet S) (fix : B.Fixes x) :
    x ∈ B.onSet B.Aᶜ := by
  obtain ⟨T,t,n⟩ := exists_subset_card_eq (s := B.Aᶜ) (n := 7)
    (by rw [card_compl,B.size]; omega)
  let U := S ∩ B.Aᶜ ∪ T
  have p : (σ x).support ⊆ U := by
    intro i r
    exact mem_union_left _ (mem_inter.mpr
      ⟨B.support m r,mem_compl.mpr fun a => Perm.mem_support.mp r (fix _ a)⟩)
  have q : 7 ≤ U.card := n.ge.trans (card_le_card subset_union_right)
  obtain ⟨y,w,e⟩ := B.full h large q p
  have u : U ⊆ S ∪ T := union_subset_union inter_subset_left (Finset.Subset.refl _)
  have room : (S ∪ T).card + 7 ≤ Fintype.card I := by
    have := card_union_le S T
    omega
  have same := s.local_injective h large faith d room
    (B.mono u w) (B.mono subset_union_left m) e
  rw [←same]
  exact B.mono (union_subset inter_subset_right t) w

theorem Apart.short_transfers (s : B.Apart ρ) (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (faith : Function.Injective ρ) (d : Dense ρ D) (m : B.Short x) : B.Transfers x := by
  rintro a b ⟨S,n,u⟩ ⟨T,k,w⟩ f
  obtain ⟨R,l,r⟩ := m
  let J := S ∪ T ∪ R
  have size : J.card ≤ 48 := by
    have := card_union_le S T
    have := card_union_le (S ∪ T) R
    unfold J
    omega
  have sa : S ⊆ J := subset_union_left.trans subset_union_left
  have tb : T ⊆ J := subset_union_right.trans subset_union_left
  apply s.off_block h large faith d size _ f
  exact (B.onSet J).mul_mem ((B.onSet J).mul_mem ((B.onSet J).inv_mem (B.mono tb w))
    (B.mono subset_union_right r)) (B.mono sa u)

end QIso.Supplement.Alternating.Block
