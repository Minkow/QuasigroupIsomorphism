import Quasigroup.Joint

/-!
# A normal subgroup whose visible image is elementary abelian (§8)

The current action need not be faithful. Minimality concerns subgroups
with nontrivial image, so the same argument applies on the blocks.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup
namespace QIso.Overlap
variable {G H : Type*} [Group G] [Group H] {R M : Subgroup G} {ρ : G →* H}

theorem strict_derived (M : Subgroup G) [IsSolvable M] (h : M ≠ ⊥) :
    ⁅M,M⁆ < M := by
  letI : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr h
  have ht : (⊤ : Subgroup M).map M.subtype = M := by
    rw [← MonoidHom.range_eq_map,range_subtype]
  have hs := map_subtype_lt_map_subtype.mpr
    (IsSolvable.commutator_lt_top_of_nontrivial M)
  rwa [_root_.commutator,map_commutator,ht] at hs

structure ElementaryImage (ρ : G →* H) (M : Subgroup G) (p : ℕ) : Prop where
  prime : p.Prime
  comm : ∀ a ∈ M, ∀ b ∈ M, ρ a * ρ b = ρ b * ρ a
  power : ∀ a ∈ M, (ρ a)^p = 1

theorem elementary_image [Finite H] [M.Normal] [IsSolvable M] (nonzero : ¬ M ≤ ρ.ker)
    (mini : ∀ K : Subgroup G, K.Normal → K ≤ M → (¬ K ≤ ρ.ker) → M ≤ K) :
    ∃ p, ElementaryImage ρ M p := by
  have hne : M ≠ ⊥ := fun e => nonzero (e.le.trans bot_le)
  have comm : ⁅M,M⁆ ≤ ρ.ker := by
    by_contra hn
    exact (strict_derived M hne).not_ge (mini _ inferInstance (commutator_le_left _ _) hn)
  have he (a : G) (ha : a ∈ M) (b : G) (hb : b ∈ M) : ρ a * ρ b = ρ b * ρ a := by
    have h := MonoidHom.mem_ker.mp (comm (commutator_mem_commutator ha hb))
    rwa [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at h
  have hnt : Nontrivial (M.map ρ) :=
    (nontrivial_iff_ne_bot _).mpr fun h => nonzero ((Subgroup.map_eq_bot_iff _).mp h)
  have hcard : Nat.card (M.map ρ) ≠ 1 := fun e =>
    not_nontrivial_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp e).1 hnt
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd hcard
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b,ord⟩ := exists_prime_orderOf_dvd_card' p dvd
  have hpow : b.val^p = 1 := by
    have h : b ^ p = 1 := ord ▸ pow_orderOf_eq_one b
    exact congrArg Subtype.val h
  have hb : b.val ≠ 1 := by
    intro e
    have h : b = 1 := Subtype.ext e
    exact hp.ne_one (ord.symm.trans (orderOf_eq_one_iff.mpr h))
  let K : Subgroup G := {
    carrier := {a | a ∈ M ∧ (ρ a)^p = 1}
    one_mem' := ⟨M.one_mem,by simp⟩
    mul_mem' := by
      intro a b ha hb
      have e : Commute (ρ a) (ρ b) := he a ha.1 b hb.1
      exact ⟨M.mul_mem ha.1 hb.1,by rw [map_mul,e.mul_pow,ha.2,hb.2,one_mul]⟩
    inv_mem' := by
      intro a ha
      exact ⟨M.inv_mem ha.1,by rw [map_inv,inv_pow,ha.2,inv_one]⟩
  }
  have hn : K.Normal := by
    constructor
    intro a ha g
    exact ⟨(inferInstance : M.Normal).conj_mem _ ha.1 _,
      by rw [map_mul,map_mul,map_inv,conj_pow,ha.2,mul_one,mul_inv_cancel]⟩
  have hv : ¬ K ≤ ρ.ker := by
    intro bad
    obtain ⟨a,ha,h⟩ := mem_map.mp b.property
    exact hb (h.symm.trans (MonoidHom.mem_ker.mp (bad (show a ∈ K from ⟨ha,h ▸ hpow⟩))))
  have hl := mini K hn (fun _ h => h.1) hv
  exact ⟨p,hp,he,fun _ ha => (hl ha).2⟩

theorem visible [Finite G] [Finite H] [R.Normal] [IsSolvable R] (moves : ¬ R ≤ ρ.ker) :
    ∃ (M : Subgroup G) (p : ℕ), M.Normal ∧ M ≤ R ∧ (¬ M ≤ ρ.ker) ∧
      ElementaryImage ρ M p := by
  letI : Finite (Subgroup G) := Finite.of_injective (fun M : Subgroup G => (M : Set G)) SetLike.coe_injective
  let T := {M : Subgroup G | M.Normal ∧ M ≤ R ∧ ¬ M ≤ ρ.ker}
  obtain ⟨M,⟨hn,le,m⟩,mini⟩ :=
    (Set.toFinite T).exists_minimalFor id T ⟨R,inferInstance,le_rfl,moves⟩
  letI : IsSolvable M := solvable_of_solvable_injective (Subgroup.inclusion_injective le)
  obtain ⟨p,hp⟩ := elementary_image m (fun K h k hv => mini ⟨h,k.trans le,hv⟩ k)
  exact ⟨M,p,hn,le,m,hp⟩

end QIso.Overlap
