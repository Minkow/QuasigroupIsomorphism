import Supplement.PolarModel.Cover
import Supplement.LinearModel.Levi
import Supplement.PolarPair.Levi
import Supplement.Index.Isometries
import Quasigroup.WittRecover

/-!
# Restriction to the split Levi subgroup

The special linear group on the chosen hyperbolic pairs is
centrally closed. Its map into the projective group lifts through
the given cover. Opposite elementary matrices certify that the
lift acts nontrivially.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting Moving
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {n : ℕ} {C : Chart O n}
  {i j k l : Fin n}
open BlockTest Separation.Extension

abbrev project (O : Model K W) :=
  QuotientGroup.mk' (center (Recognition.Derived O))

def embed (C : Chart O n) (m : 4 < n) : Matrix.SpecialLinearGroup (Fin n) K →* Recognition.Derived O :=
  (linear C).codRestrict _ (linear_mem C (by omega))

def Matches (C : Chart O n) (m : 4 < n) (π : G →* Projectivization (fullGroup O))
    (f : Matrix.SpecialLinearGroup (Fin n) K →* G) : Prop := ∀ r, π (f r) = project O (embed C m r)

theorem levi_lift [Finite K] [Finite G] (c : Cover π p) (C : Chart O n) (m : 4 < n) :
    ∃ f : Matrix.SpecialLinearGroup (Fin n) K →* G, Matches C m π f := by
  have z : Central π.ker := central_iff.mpr c.kernel.le
  have h : 5 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  exact Closed.lifts (Steinberg.Cover.sl_closed _ K h) (Special.derived h K)
    π z ((project O).comp (embed C m)) (by rw [MonoidHom.range_eq_top.mpr c.onto]; exact le_top)

variable {f : Matrix.SpecialLinearGroup (Fin n) K →* G} {m : 4 < n}

theorem Matches.visible (s : Matches C m π f) (ij : i ≠ j) :
    π (f (move K ij 1)) ≠ 1 := by
  rw [s (move K ij 1)]
  intro e
  have t := (QuotientGroup.eq_one_iff (embed C m (move K ij 1))).mp e
  have inj : Function.Injective (linear C) :=
    (Trim.faithful C).comp (Hyperbolic.levi_injective O.s)
  apply opposite (K := K) ij
  apply inj
  rw [map_mul,map_mul]
  exact congrArg Subtype.val (mem_center_iff.mp t (embed C m (move K ij.symm 1))).symm

theorem Matches.proper (s : Matches C m π f) (faith : Function.Injective ρ) :
    (op (ρ.comp f)).ker ≠ ⊤ := by
  intro h
  haveI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨i,j,d⟩ := exists_pair_ne (Fin n)
  have t := MonoidHom.mem_ker.mp ((Subgroup.eq_top_iff' _).mp h (move K d 1))
  have z : f (move K d 1) = 1 := faith (by
    rw [map_one]
    exact AddEquiv.ext (fun v => DFunLike.congr_fun t v))
  exact s.visible d (by rw [z,map_one])

end QIso.Supplement.PolarModel
