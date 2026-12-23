import Quasigroup.FibreArcExtend
import Quasigroup.SocleAut

/-! Find a pair with trivial joint centralizer by scanning triples of elements. The two-generator hypothesis proves that the finite search succeeds. It supplies no generator oracle. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreNode
open Consistency Equiv
universe u
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000

variable {U : Type u} [Group U] [Fintype U]
def testPair (p : U × U) :=
  (Finset.univ : Finset U).toList.all fun z =>
    !(decide (MulAut.conj z p.1 = p.1)) || !(decide (MulAut.conj z p.2 = p.2)) || decide (z = 1)

theorem pair_iff (p : U × U) : testPair p = true ↔
    ∀ z : U, MulAut.conj z p.1 = p.1 → MulAut.conj z p.2 = p.2 → z = 1 := by
  simp [testPair,imp_iff_not_or,or_assoc]

def pin (U : Type u) [Group U] [Fintype U] := FibreArc.first (@testPair U _ _)

variable (two : Factors.PairGeneration.{u}) [IsSimpleGroup U] (h : Diagonal.Nonabelian U)
include two h in
theorem pair : testPair (pin U) = true := by
  apply FibreArc.accepts (p := @testPair U _ _)
  obtain ⟨a,b,hg⟩ := two U h
  refine ⟨(a,b),(pair_iff _).mpr ?_⟩
  intro z e f
  have eq : (MulAut.conj z).toMonoidHom = MonoidHom.id U := by
    apply MonoidHom.eq_of_eqOn_dense hg
    intro x hx
    rcases hx with rfl|hx
    · exact e
    obtain rfl : x = b := hx
    exact f
  apply Diagonal.unique_inner h
  intro x
  rw [inv_one,one_mul,mul_one]
  exact DFunLike.congr_fun eq x

end QIso.FibreNode

