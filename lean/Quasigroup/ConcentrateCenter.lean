import Quasigroup.ConcentrateCosets

/-! Equivariance follows from the greatest optimum. There is no enumeration over the set of tied minimizers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y]

def Least (S : Finset X) (U : AddSubgroup X) := ∀ V, objective S U ≤ objective S V

def Greatest (S : Finset X) (U : AddSubgroup X) :=
  Least S U ∧ ∀ V, Least S V → V ≤ U

omit [Fintype X] in
theorem scores [Nonempty S] :
    objective S U = value (fun x : S => x.val) U := (value_counts _ _).symm

omit [Fintype X] in
theorem as_law [Nonempty S] :
    Greatest S U ↔ LargestBest (Law.uniform S) (fun x : S => x.val) U := by
  simp only [Greatest,Least,scores,value_eq _ Subtype.val_injective,LargestBest,BestGroup]

theorem exists_center (live : S.Nonempty) : ∃! U : AddSubgroup X, Greatest S U := by
  letI := nonempty_coe_sort.mpr live
  simp_rw [as_law]
  exact unique_largest _ _

def center (S : Finset X) : AddSubgroup X :=
  if live : S.Nonempty then (exists_center live).exists.choose else ⊥

theorem canonical (live : S.Nonempty) : Greatest S (center S) := by
  rw [center,dif_pos live]
  exact (exists_center live).exists.choose_spec

theorem unique (live : S.Nonempty) (v : Greatest S U) : U = center S :=
  (exists_center live).unique v (canonical live)

include c in
omit [Fintype X] [Fintype Y] in
theorem best_iff (live : S.Nonempty) :
    Least S U ↔ Least T (Median.transport e U) := by
  constructor
  · intro b V
    have t := b (Median.transport e.symm V)
    rw [same_score c _ live,same_score c _ live,show
      Median.transport e (Median.transport e.symm V) = V from Median.back e.symm V] at t
    exact t
  intro b V
  rw [same_score c _ live,same_score c _ live]
  exact b _

include c in
theorem transport (live : S.Nonempty) : Median.transport e (center S) = center T := by
  have y : T.Nonempty := nonempty_coe_sort.mp <|
    (nonempty_coe_sort.mpr live).map (rename c)
  apply unique _ y
  have v := canonical live
  refine ⟨(best_iff c _ live).mp v.1,fun V a => ?_⟩
  have t : Median.transport e (Median.transport e.symm V) = V := Median.back e.symm V
  have u := (best_iff c (Median.transport e.symm V) live).mpr (by rwa [t])
  have g : Median.transport e (Median.transport e.symm V) ≤ Median.transport e (center S) :=
    AddSubgroup.map_mono (v.2 _ u)
  rwa [t] at g

end QIso.Concentration

