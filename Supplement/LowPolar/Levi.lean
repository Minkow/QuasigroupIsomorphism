import Supplement.PolarIndex.Minimum
import Supplement.PolarPair.Levi
import Supplement.LinearPair.Derived
import Supplement.Index.LinearDegree
import Supplement.Threshold.Tests

/-!
# A linear subgroup from two or three hyperbolic pairs

For more than three scalars the linear subgroup is perfect even
on two pairs. Its map to the central quotient has central kernel
by faithfulness before the quotient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

open Trim Hyperbolic PolarPair
open _root_.Matrix (SpecialLinearGroup)

variable (C : Chart O n) (large : 3 < Nat.card K)

omit [Finite K] [Finite V] in
theorem carries (a : SpecialLinearGroup (Fin n) K) : linear C a ∈ fullGroup O :=
  Trim.carries C ⟨_,basic O.s _ (show levi O.s a ∈ elementaryGroup O.s (Fin n) from
    levi_mem O.s a),rfl⟩

include large in
omit [Finite V] in
theorem image (a : SpecialLinearGroup (Fin n) K) : linear C a ∈ Recognition.Derived O := by
  have t : (⊤ : Subgroup (SpecialLinearGroup (Fin n) K)).map (linear C) ≤ fullGroup O := by
    rintro _ ⟨g,_,rfl⟩
    exact carries C g
  have r := commutator_mono t t
  rw [←map_commutator,SL.derived (Or.inr large)] at r
  exact r ⟨a,trivial,rfl⟩

def block (large : 3 < Nat.card K) :
    SpecialLinearGroup (Fin n) K →* Recognition.Derived O :=
  (linear C).codRestrict _ (image C large)

def project (large : 3 < Nat.card K) :
    SpecialLinearGroup (Fin n) K →* Projectivization (fullGroup O) :=
  (QuotientGroup.mk' (center (Recognition.Derived O))).comp (block C large)

omit [Finite V] in
theorem kernel : (project C large).ker ≤ center (SpecialLinearGroup (Fin n) K) := by
  intro a k
  have u := (QuotientGroup.eq_one_iff (block C large a)).mp (MonoidHom.mem_ker.mp k)
  have inj : Function.Injective (linear C) :=
    (Trim.faithful C).comp (levi_injective O.s)
  apply mem_center_iff.mpr
  intro b
  apply inj
  rw [map_mul,map_mul]
  exact congrArg Subtype.val (mem_center_iff.mp u (block C large b))

omit [Finite V] in
theorem detected (d : 2 ≤ n) : (project C large).ker ≠ ⊤ := by
  intro h
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have e : i ≠ j := by intro u; exact Nat.zero_ne_one (congrArg Fin.val u)
  have t := kernel C large (show BlockTest.move K e 1 ∈ (project C large).ker by rw [h]; trivial)
  exact BlockTest.opposite (K := K) e (mem_center_iff.mp t (BlockTest.move K e.symm 1)).symm

include C large in
omit [Finite V] in
theorem long [Finite T] (d : 2 ≤ n) (e : T ≃* Projectivization (fullGroup O)) :
    ∃ t : T, Nat.card K - 1 ≤ 2 * orderOf t := by
  let π := e.symm.toMonoidHom.comp (project C large)
  have k : π.ker ≠ ⊤ := by
    intro t
    apply detected C large d
    apply top_unique
    intro a h
    have r : e.symm (project C large a) = 1 :=
      MonoidHom.mem_ker.mp (show a ∈ π.ker by rw [t]; exact h)
    exact MonoidHom.mem_ker.mpr (e.symm.injective (r.trans (map_one _).symm))
  exact SL.long_element k

include C large in
omit [Finite V] in
theorem index [Finite T] [IsSimpleGroup T] (d : 3 ≤ n)
    (e : T ≃* Projectivization (fullGroup O)) : Nat.card K ^ (n-1) ≤ leastIndex T := by
  obtain ⟨X,_,ρ,k,m⟩ := Index.least T
  let W := Fin n → K
  have t : finrank K W = n := by simp [W]
  have u : 2 < finrank K W := by omega
  let l : SpecialLinearGroup (Fin n) K ≃* Recognition.Special K W := by
    rw [Recognition.Special,special_derived u]
    exact SL.coordinates (N := Fin n) (K := K)
  let f := ((ρ.comp e.symm.toMonoidHom).comp (project C large)).comp l.symm.toMonoidHom
  have h : f.ker ≤ center (Recognition.Special K W) := by
    intro g r
    have b : ρ (e.symm (project C large (l.symm g))) = 1 := MonoidHom.mem_ker.mp r
    have q : project C large (l.symm g) = 1 :=
      (k.comp e.symm.injective) (b.trans (by simp))
    have x := kernel C large (MonoidHom.mem_ker.mpr q)
    refine mem_center_iff.mpr fun y => l.symm.injective ?_
    rw [map_mul,map_mul]
    exact mem_center_iff.mp x _
  obtain ⟨v,z⟩ := Recognition.outside (U := (⊥ : Submodule K W)) (by rw [finrank_bot]; omega)
  obtain ⟨a,_,p⟩ := Recognition.functional z
  have nz : a ≠ 0 := by intro eq; rw [eq,LinearMap.zero_apply] at p; exact zero_ne_one p
  have s := Index.Linear.degree u f h nz
  rwa [t,m] at s

end QIso.Supplement.LowPolar
