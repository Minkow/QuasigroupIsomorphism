import Quasigroup.WeightSplit
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# The multiplicity-weighted invariant Ω of §8

The cost of an alternating simple factor is its degree. Every other
nonabelian simple occurrence contributes the logarithm of the least
index of a proper subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup Equiv
namespace QIso.Overlap
variable {G H : Type*} [Group G] [Group H] [Nontrivial G] [Nontrivial H]

theorem attained (G : Type*) [Group G] [Nontrivial G] :
    ∃ U : Subgroup G, U ≠ ⊤ ∧ U.index = leastIndex G := by
  unfold leastIndex
  exact Nat.find_spec (show ∃ n, ∃ U : Subgroup G, U ≠ ⊤ ∧ U.index = n from
    ⟨_,⊥,bot_ne_top,rfl⟩)

theorem leastIndex_invariant (d : G ≃* H) : leastIndex H ≤ leastIndex G := by
  obtain ⟨A,ha,h⟩ := attained G
  have ne : A.map d.toMonoidHom ≠ ⊤ := fun eq => ha
    (Subgroup.map_injective (f := d.toMonoidHom) d.injective
      (eq.trans (Subgroup.map_top_of_surjective d.toMonoidHom d.surjective).symm))
  exact (leastIndex_le ne).trans_eq ((A.index_map_equiv d).trans h)

theorem leastIndex_iso (e : G ≃* H) : leastIndex G = leastIndex H :=
  le_antisymm (leastIndex_invariant e.symm) (leastIndex_invariant e)

theorem leastIndex_two (G : Type*) [Group G] [Nontrivial G] [Finite G] :
    2 ≤ leastIndex G := by
  obtain ⟨U,hu,h⟩ := attained G
  have ne : U.index ≠ 1 := fun e => hu (Subgroup.index_eq_one.mp e)
  have := leastIndex_pos G
  omega

theorem leastIndex_action {α : Type*} [Fintype α] (f : G →* Perm α)
    (faithful : Function.Injective f) : leastIndex G ≤ Fintype.card α := by
  letI := MulAction.compHom α f
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  have h : ∃ a, f g a ≠ a := by
    by_contra! he
    exact hg (faithful (by rw [map_one]; exact Perm.ext he))
  obtain ⟨a,ha⟩ := h
  have ne : MulAction.stabilizer G a ≠ ⊤ := by
    intro e
    have h' : g ∈ MulAction.stabilizer G a := by rw [e]; trivial
    exact ha (MulAction.mem_stabilizer_iff.mp h')
  exact (leastIndex_le ne).trans (orbit_limit a)

end QIso.Overlap

namespace QIso.Factors
open Overlap Diagonal
universe u
variable {G H : Type u} [Group G] [Group H]

abbrev Alt (l : ℕ) := ↥(alternatingGroup (Fin l))

def Alternating (G : Type*) [Group G] (l : ℕ) :=
  5 ≤ l ∧ Nonempty (G ≃* Alt l)

theorem alt_iso (e : G ≃* H) : Alternating G = Alternating H := by
  ext l
  exact ⟨fun ⟨hl,⟨a⟩⟩ => ⟨hl,⟨e.symm.trans a⟩⟩,fun ⟨hl,⟨a⟩⟩ => ⟨hl,⟨e.trans a⟩⟩⟩

theorem comm_iso (e : G ≃* H) : Nonabelian G ↔ Nonabelian H := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨e x,e y,fun he => h (e.injective (by rw [map_mul,map_mul,he]))⟩
  · rintro ⟨x,y,h⟩
    exact ⟨e.symm x,e.symm y,fun he => h (e.symm.injective (by rw [map_mul,map_mul,he]))⟩

def degreeCost (P : ℕ → Prop) (n : ℕ) :=
  if h : ∃ l, P l then (Nat.find h:ℝ) else Real.logb 2 n

def factorWeight (G : Type*) [Group G] [Nontrivial G] :=
  if Nonabelian G then degreeCost (Alternating G) (leastIndex G) else 0

def omegaWeight : Weight.{u} where
  value G _ _ := factorWeight G
  iso := by
    intro G H _ _ _ _ e
    rw [factorWeight,factorWeight,comm_iso e,alt_iso e,leastIndex_iso e]

def omegaSum (G : Type u) [Group G] [Finite G] := omegaWeight.total G

theorem omega_extension [Finite G] [Finite H] (f : G →* H) (hf : Function.Surjective f) :
    omegaSum G = omegaSum f.ker + omegaSum H := omegaWeight.extension f hf

theorem omega_simple [Finite G] [IsSimpleGroup G] : omegaSum G = factorWeight G :=
  (omegaWeight.series G).simple

theorem factorial_cost {l : ℕ} (h : 5 ≤ l) : 2 * 2^l ≤ l.factorial := by
  induction l, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ,pow_succ,← mul_assoc,mul_comm _ 2]
    exact Nat.mul_le_mul (by omega) ih

theorem alt_order {l : ℕ} (hl : 5 ≤ l) : 2*Nat.card (Alt l) = l.factorial := by
  letI := Fin.nontrivial_iff_two_le.mpr (show 2 ≤ l by omega)
  rw [two_mul_nat_card_alternatingGroup,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]

theorem degree_unique {l k : ℕ} (hl : Alternating G l) (hk : Alternating G k) : l = k := by
  obtain ⟨l5,⟨a⟩⟩ := hl
  obtain ⟨k5,⟨b⟩⟩ := hk
  have h : l.factorial = k.factorial := by
    rw [← alt_order l5,← alt_order k5, Nat.card_congr (a.symm.trans b).toEquiv]
  rcases lt_trichotomy l k with lt|eq|lt
  · exact (ne_of_lt (Nat.factorial_lt_of_lt (by omega) lt) h).elim
  · exact eq
  · exact (ne_of_gt (Nat.factorial_lt_of_lt (by omega) lt) h).elim

theorem factor_alt [Nontrivial G] (nonab : Nonabelian G) {l : ℕ}
    (h : Alternating G l) : factorWeight G = l := by
  rw [factorWeight,if_pos nonab,degreeCost,dif_pos (show ∃ l, Alternating G l from ⟨l,h⟩)]
  exact congrArg Nat.cast (degree_unique (Nat.find_spec _) h)

end QIso.Factors
