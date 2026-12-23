import Quasigroup.MixedInput

/-! All single-block calls may use different subgroups. Reserve the
same allowance for each visited leaf, including leaves that fail. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {I : Type r} [MulAction G I]

namespace Readings
variable [Finite G] (r : Readings G M I) (P : Patch G M) (w : M) {b : ℕ}

abbrev Leaf (b : ℕ) :=
  ∀ (u : G) (S : List G) (i : I), (∀ g ∈ groupOf S, g • i = i) →
    Charged (fun g : groupOf S => r.test P w i (u*g.val)) b

variable (leaf : r.Leaf P w b)

def atom (u : G) (S : List G) (i : I) : State G :=
  if h : ∀ g ∈ groupOf S, g • i = i then
    (unshift (A := r.test P w i) (u := u) (S := S) (leaf u S i h)).val
  else none

theorem single : Soluble.Single (r.test P w) (r.atom P w leaf) := by
  intro u S i h
  rw [atom,dif_pos h]
  exact (unshift (A := r.test P w i) (u := u) (S := S) (leaf u S i h)).property

variable [Fintype I] [DecidableEq I] (x : Input G)

def run := Soluble.execute (r.atom P w leaf) x.member 1 x.gens
  (Finset.univ : Finset I).toList

theorem run_ok (sol : Soluble.SolubleOn x.gens I) :
    let y := r.run P w leaf x
    (reply y.state).Correct (fun g => P.error g = w) ∧
      y.nodes ≤ Fintype.card I ^ 12 ∧ y.leaves ≤ Fintype.card I ^ 11 := by
  intro y
  have inv : Soluble.Invariant x.gens (Finset.univ : Finset I).toList.toFinset := by
    intro g _ i _
    simp
  have t := Soluble.solve_ten (r.atom P w leaf) x.test (r.local_test P w)
    (r.single P w leaf) 1 inv sol
  refine ⟨fun g => Iff.trans ?_ (t.1 g),?_⟩
  · change P.error g = w ↔ _
    rw [← r.all P w g]
    unfold Soluble.GoalAt Soluble.Matches
    rw [x.all]
    simp [coset]
  simpa only [Finset.toList_toFinset,Finset.card_univ] using t.2

def onBlocks (sol : Soluble.SolubleOn x.gens I) :
    P.Counted w (Fintype.card I ^ 11 * b) :=
  ⟨⟨_,(r.run_ok P w leaf x sol).1⟩,(r.run P w leaf x).leaves*b,
    Nat.mul_le_mul_right b (r.run_ok P w leaf x sol).2.2⟩

end Readings

end QIso.Mixed
