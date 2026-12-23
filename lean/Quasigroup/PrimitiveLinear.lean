import Quasigroup.BlockRestriction
import Quasigroup.LinearFlag
import Quasigroup.PermutationMass

/-!
# The small-index input for primitive irreducible linear groups

Only the existence and index of a normal quasisimple subgroup enter
here. No assertion about the nature of its representation is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Diagonal Equiv
universe u

structure Elementary (E : Type u) [Group E] (p : ℕ) : Prop where
  prime : p.Prime
  comm : ∀ a b : E, a*b = b*a
  exponent : ∀ a : E, a^p = 1

variable {p : ℕ} {E V : Type u} [Group E] [Group V] {H : Subgroup (MulAut E)}
    {w : Weight.{u}} {a : ℝ}

theorem Elementary.image (e : Elementary E p) (f : E →* V) (hf : Function.Surjective f) :
    Elementary V p := by
  refine ⟨e.prime,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := hf x
    obtain ⟨v,rfl⟩ := hf y
    rw [← map_mul,← map_mul,e.comm u v]
  · intro x
    obtain ⟨u,rfl⟩ := hf x
    rw [← map_pow,e.exponent,map_one]

theorem Elementary.subgroup (e : Elementary E p) (A : Subgroup E) : Elementary A p :=
  ⟨e.prime,fun x y => Subtype.ext (e.comm x.val y.val),fun x => Subtype.ext (e.exponent x.val)⟩

/-- The part of Halasi–Maróti–Pyber–Qiao, Theorem 3.1, used here.
The space and the subgroup are in multiplicative notation. -/
def PrimitiveLinear (a : ℝ) :=
  ∀ (E : Type u) [Group E] [Finite E] [Nontrivial E] (p : ℕ), Elementary E p →
    ∀ H : Subgroup (MulAut E), Irreducible H → IsEmpty (DirectBlocks H) →
      bits H ≤ a*bits E ∨
      ∃ (D : Subgroup H) (_ : D.Normal), bits (H ⧸ D) ≤ 5*bits E ∧
        IsSimpleGroup (centralQuotient D) ∧ Nonabelian (centralQuotient D)

def Admissible (w : Weight.{u}) (H : Subgroup (MulAut E)) : Prop :=
  w = indexWeight ∨ w = linearWeight ∧ IsSolvable H ∧ Irreducible H

theorem Admissible.positive (h : Admissible w H) : w.Positive := by
  rcases h with rfl|⟨rfl,_⟩
  · exact index_positive
  · exact Weight.plus_positive index_positive

theorem Admissible.bounded (h : Admissible w H) (G : Type u) [Group G] [Finite G] :
    w.total G ≤ bits G := by
  rcases h with rfl|⟨rfl,_⟩
  · exact index_bits
  · exact linear_bits _

theorem Admissible.local_action (h : Admissible w H) (D : DirectBlocks H) (i : D.I) :
    Admissible w (D.action i).range := by
  rcases h with rfl|⟨rfl,sol,irr⟩
  · exact .inl rfl
  exact .inr ⟨rfl,solvable_of_surjective (D.action i).rangeRestrict_surjective,
    D.local_irreducible irr i⟩

theorem Admissible.quasi (h : Admissible w H) (D : Subgroup H)
    [IsSimpleGroup (centralQuotient D)] (na : Nonabelian (centralQuotient D)) :
    w = indexWeight := by
  rcases h with rfl|⟨_,sol,_⟩
  · rfl
  haveI : IsSolvable (centralQuotient D) :=
    solvable_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center D))
  obtain ⟨x,y,ne⟩ := na
  exact (ne (IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance x y)).elim

theorem primitive_linear (jp : PrimitiveLinear.{u} a) [Finite E] [Nontrivial E]
    (e : Elementary E p) (h : Admissible w H) (irr : Irreducible H)
    (prim : IsEmpty (DirectBlocks H)) :
    w.total H ≤ max a 6 * bits E := by
  rcases jp E p e H irr prim with small|⟨D,n,low,s,na⟩
  · exact ((h.bounded _).trans small).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (bits_nonneg _))
  have eq := h.quasi D na
  subst w
  let ρ := (MulAut.toPerm E).comp (H.subtype.comp D.subtype)
  have inj : Function.Injective ρ := fun x y he => Subtype.ext (Subtype.ext
    (MulEquiv.ext (fun t => DFunLike.congr_fun he t)))
  have main : indexMass D ≤ bits E := center_small ρ inj na
  change indexMass H ≤ _
  rw [index_normal D]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (bits_nonneg _))
  linarith [index_bits (G := H ⧸ D)]

end QIso.Factors
