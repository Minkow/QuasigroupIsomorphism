import Quasigroup.Socle
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Persistence of forcing under projection (§7, K.6)

One complement proof works for the elementary abelian and nonabelian
layers. It uses no splitting of the input row and no representation
classification. The projections from that row must be onto. The inputs
together must distinguish row elements.
-/
set_option autoImplicit false
namespace QIso.Socle
open Subgroup
universe u v w x
variable {G : Type u} [Group G] {V : Type v} [Group V] {p : ℕ}

theorem Elementary.image {A : Subgroup G} (h : Elementary p A) (f : G →* V) :
    Elementary p (A.map f) := by
  intro hp
  obtain ⟨comm, pow⟩ := h hp
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (comm _ hx _ hy).map f
  · rintro _ ⟨x, hx, rfl⟩
    rw [← map_pow, pow x hx, map_one]

theorem selected_image (p : ℕ) (f : G →* V) (hf : Function.Surjective f) :
    (selected p G).map f ≤ selected p V := by
  apply map_le_iff_le_comap.mpr
  apply selected_le
  intro A ha he
  apply map_le_iff_le_comap.mp
  by_cases nz : A.map f = ⊥
  · rw [nz]; exact bot_le
  · exact atom_le (ha.project f hf nz) (he.image f)

variable {I : Type w} {K : I → Type x} [∀ i, Group (K i)]
  (π : ∀ i, G →* K i)
  (onto : ∀ i, Function.Surjective (π i))
  (separate : ∀ x : G, (∀ i, π i x = 1) → x = 1)

def common (p : ℕ) (π : ∀ i, G →* K i) : Subgroup G :=
  ⨅ i, (selected p (K i)).comap (π i)

theorem mem_common (x : G) : x ∈ common p π ↔ ∀ i, π i x ∈ selected p (K i) := by
  simp [common, Subgroup.mem_iInf]

theorem common_normal (p : ℕ) : (common p π).Normal :=
  normal_iInf_normal fun i => by
    letI : (selected p (K i)).Normal := selected_normal
    exact normal_comap _

include separate in
theorem common_elementary (p : ℕ) : Elementary p (common p π) := by
  intro hp
  constructor
  · intro x hx y hy
    change x * y = y * x
    rw [← mul_inv_eq_one]
    apply separate
    intro i
    have h := (selected_elementary (G := K i) hp).1 _
      ((mem_common π x).mp hx i) _ ((mem_common π y).mp hy i)
    rw [map_mul, map_inv, map_mul, map_mul, h.eq, mul_inv_cancel]
  · intro x hx
    apply separate
    intro i
    rw [map_pow]
    exact (selected_elementary (G := K i) hp).2 _ ((mem_common π x).mp hx i)

attribute [local instance] subgroupsFinite

include separate in
theorem visible {M : Subgroup G} (hm : M ≠ ⊥) :
    ∃ i, ∃ x ∈ M, π i x ≠ 1 := by
  by_contra! h
  apply hm
  exact (Subgroup.eq_bot_iff_forall M).mpr (fun x hx => separate x fun i => h i x hx)

include onto separate in
/-- The kernel of all the coarse input maps is exactly the selected
socle of the subdirect row, not just a subgroup of it. -/
theorem subdirect [Finite G] [∀ i, Finite (K i)] (p : ℕ) :
    common p π = selected p G := by
  apply le_antisymm
  · by_contra h
    let failures := {A : Subgroup G | A.Normal ∧ A ≤ common p π ∧ ¬A ≤ selected p G}
    have nonempty : failures.Nonempty := ⟨_, common_normal π p, le_rfl, h⟩
    obtain ⟨A, ha, minimal⟩ := (Set.toFinite failures).exists_minimal nonempty
    obtain ⟨na, contained, fails⟩ := ha
    have anz : A ≠ ⊥ := fun e => fails (e ▸ bot_le)
    obtain ⟨M, ma, atom⟩ := atom_inside na anz
    have special : Elementary p M := by
      intro hp
      obtain ⟨comm, pow⟩ := common_elementary π separate p hp
      exact ⟨fun x hx y hy => comm x (contained (ma hx)) y (contained (ma hy)),
        fun x hx => pow x (contained (ma hx))⟩
    have msel := atom_le atom special
    obtain ⟨i, x, hx, nz⟩ := visible π separate atom.nonzero
    obtain ⟨C, nc, disj, cover⟩ := complement p (atom.normal.map (π i) (onto i))
    let R := A ⊓ C.comap (π i)
    have small : R ≤ selected p G := by
      by_contra nle
      have nr : R.Normal := normal_inf_normal _ _
      have reverse : A ≤ R := minimal (show R ∈ failures from ⟨nr, le_trans inf_le_left contained, nle⟩)
        inf_le_left
      have inside : π i x ∈ C := (reverse (ma hx)).2
      exact nz (Subgroup.disjoint_def.mp disj (mem_map_of_mem _ hx) inside)
    apply fails
    intro g hg
    have im := cover ((mem_common π g).mp (contained hg) i)
    obtain ⟨m, hm, c, hc, eq⟩ := factor _ _ im
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hm
    have hr : y⁻¹*g ∈ R := by
      refine ⟨A.mul_mem (A.inv_mem (ma hy)) hg, ?_⟩
      change π i (y⁻¹*g) ∈ C
      rwa [map_mul, map_inv, ← eq, inv_mul_cancel_left]
    simpa only [mul_inv_cancel_left] using
      (selected p G).mul_mem (msel hy) (small hr)
  · intro g hg
    apply (mem_common π g).mpr
    exact fun i => selected_image p (π i) (onto i) (mem_map_of_mem _ hg)

include onto separate in
/-- Equality of all coarse inputs implies equality of the coarse output.
Elements are compared by ratios, so this also treats two translates
of the same row subgroup. -/
theorem coarse [Finite G] [∀ i, Finite (K i)] (p : ℕ) (φ : G →* V)
    (surj : Function.Surjective φ) (g h : G)
    (inputs : ∀ i, (π i g)⁻¹ * π i h ∈ selected p (K i)) :
    (φ g)⁻¹ * φ h ∈ selected p V := by
  have e : g⁻¹*h ∈ common p π := by
    apply (mem_common π _).mpr
    intro i
    rw [map_mul, map_inv]
    exact inputs i
  rw [subdirect π onto separate p] at e
  rw [← map_inv, ← map_mul]
  exact selected_image p φ surj (mem_map_of_mem _ e)

include separate in
/-- Fine restrictions inherit the original uniqueness without an
additional surjectivity hypothesis. -/
theorem restrict (L : Subgroup G) (g h : L) (eq : ∀ i, π i g = π i h) : g = h := by
  apply Subtype.ext
  rw [← inv_mul_eq_one]
  exact separate _ fun i => by rw [map_mul, map_inv, eq i, inv_mul_cancel]

end QIso.Socle
