import Quasigroup.CoverSquare

/-! Descending through the cover costs at most the size of one
coordinate kernel. Equality of chosen lifts on that coordinate suffices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Cover
variable {ι : Type u} {C W : ι → Type u} [∀ i, Group (C i)] [∀ i, Group (W i)]
    (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i)

variable {π z}

theorem lost {b : ℕ} {i : ι} [Finite (W i)]
    (s : Slices (up π z) (above π z b)) [(part π z b i).Normal] :
    Nat.card ((image π z b i ⊓ π.ker).map (QuotientGroup.mk' (part π z b i))) ≤
      Nat.card (z i).ker := by
  let q := QuotientGroup.mk' (part π z b i)
  let A := (image π z b i ⊓ π.ker).map q
  have rep (a : A) : ∃ x ∈ above π z b i, up π z x i ∈ (z i).ker ∧
      q (back π z x) = a.val := by
    obtain ⟨g,⟨⟨x,h,rfl⟩,k⟩,e⟩ := a.property
    refine ⟨x,h,?_,e⟩
    rw [MonoidHom.mem_ker,←coord,MonoidHom.mem_ker.mp k,Pi.one_apply]
  choose x m t e using rep
  let f : A → (z i).ker := fun a => ⟨up π z (x a) i,t a⟩
  refine Nat.card_le_card_of_injective f ?_
  intro a c h
  apply Subtype.ext
  rw [←e,←e]
  change (↑(back π z (x a)) : G ⧸ part π z b i) = ↑(back π z (x c))
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨x a / x c,⟨(above π z b i).div_mem (m a) (m c),?_⟩,map_div _ _ _⟩
  change up π z (x a / x c) = 1
  rw [map_div,div_eq_one]
  funext j
  by_cases k : i = j
  · subst j
    exact congrArg Subtype.val h
  rw [s.off i _ (m a) _ k,s.off i _ (m c) _ k]

theorem lower_image {B : Type u} [Group B] (f : G →* B) (H : Subgroup G) (n : ℕ) :
    level (H.map f) (n+1) = (level H (n+1)).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ⁅level (H.map f) (n+1),H.map f⁆ = (⁅level H (n+1),H⁆).map f
    rw [map_commutator,ih]

theorem mapped {B : Type u} [Group B] (f : G →* B) {k : ℕ} (h : ClassLE H k) :
    ClassLE (H.map f) k := by
  rw [ClassLE,lower_image,h,Subgroup.map_bot]

end Cover
end QIso.Separation
