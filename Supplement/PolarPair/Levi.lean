import Supplement.PolarPair.Axes
import Supplement.LinearPair.Weights

/-!
# Embedding the special linear group on the hyperbolic coordinates
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}
open Matrix
local notation "SL" => Matrix.SpecialLinearGroup (Fin n) K

def linear : SL →* (V ≃ₗ[K] V) := (Trim.embed C).comp (levi O.s)

theorem linear_iso (A : SL) : linear C A ∈ fullGroup O :=
  Trim.carries C ⟨_,Hyperbolic.basic O.s (Fin n) (levi_mem O.s A),rfl⟩

theorem linear_mem (room : 2 < n) (A : SL) :
    linear C A ∈ Recognition.Derived O := by
  have h : (Recognition.Derived O).comap (linear C) = ⊤ := by
    apply BlockTest.generated
    intro i j ij x
    obtain ⟨k,_,z⟩ := Finset.exists_mem_notMem_of_card_lt_card (show
        ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card by
        rwa [Finset.card_pair ij,Finset.card_univ,Fintype.card_fin])
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at z
    rw [←mul_one x,←BlockTest.across ij (Ne.symm z.1) z.2,Subgroup.mem_comap,
      map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (linear_iso C _) (linear_iso C _)
  exact (show A ∈ (Recognition.Derived O).comap (linear C) by rw [h]; trivial)

theorem tail_fixed (A : SL) (v : C.W) : linear C A (tail C v) = tail C v := by
  apply (coord C).injective
  rw [linear,MonoidHom.comp_apply,Trim.entry,tail_entry,map_zero]

theorem high_single (i : Fin n) (a : K) : high (Pi.single i a) = a • pos K i := by
  have e : Pi.single i a = a • (Pi.single i 1 : Fin n → K) := by
    convert Pi.single_smul' i a (1 : K) using 2
    simp
  rw [pos,e]
  exact Prod.ext rfl (smul_zero _).symm

theorem elementary_step (ij : i ≠ j) (a : K) :
    Short O (F C j) (a • E C i) (linear C (BlockTest.move K ij a)) := by
  intro v
  have eq (b : K) : O.s.σ O.s.η * (O.s.σ a * (-O.s.η * b)) = -O.s.σ a * b := by
    linear_combination -(O.s.σ a*b)*O.s.norm
  apply (coord C).injective
  rw [linear,MonoidHom.comp_apply,Trim.entry,←elementary_eq O.s ij a,mixed (elementary O.s ij a),Flat.eval,
    Hyperbolic.move,high_single,Hyperbolic.scale,pos_read,map_mul,map_neg,O.s.invol,
    show low (Pi.single j (1 : K)) = neg K j from rfl,neg_read,
    step,read_F,O.B.scale_left,O.twist,read_E,eq,E,F]
  simp only [map_add,map_smul,front_entry,Prod.mk_add_mk,Prod.smul_mk,smul_zero,
    add_zero,smul_smul,neg_mul_neg]
  apply Prod.ext
  · simp only [Prod.fst_add]
    abel
  simp

end QIso.Supplement.PolarPair
