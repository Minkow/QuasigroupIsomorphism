import Quasigroup.AxisPlanBook

/-! Take the derived inverse image in each matched coordinate. The projection of their product is exactly the product of the corresponding retained subgroups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisPlan
open AxisProduct SliceLift GridPanel CentralOrbit Separation Parabolic
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {pn : ι → ℕ} [∀ i, Fact (pn i).Prime]
    {a b m p N : ℕ} {k : ι → ℕ} {large : 256*(b+1)^3 < a}
    (d : Chart π pn a b)
    (A : ∀ i, Plan (roof π a i) (pn i) a b (k i) large)
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 208000
set_option synthInstance.maxSize 12000

variable [Fact p.Prime]

theorem commutes (i : Match pn p) (t u : Fin 3) (n : t < u) (j l : Side) :
    label d A i t l * label d A i u j = label d A i u j * label d A i t l :=
  (Pi.mulSingle_commute (f := fun _ : Fin 3 => Cell p a) n.ne
    (take d A i t l) (take d A i u j)).map (slot (design d A).data large i.val i.property)

def retained (i : Match pn p) := upper (roof π a i.val) (A i.val).H

def keep (p : ℕ) : Subgroup (Row pn p (Covering π a)) :=
  Subgroup.pi Set.univ (fun i : Match pn p => retained A i)

include d in
theorem projected (p : ℕ) :
    (keep A p).map (restrictNatural π a pn p) =
      Subgroup.pi Set.univ (fun i : Match pn p => (A i.val).H) := by
  ext x
  constructor
  · rintro ⟨w,e,rfl⟩ i _
    rw [restrict_at]
    exact inside (e i trivial)
  intro m
  have hit (i : Match pn p) : x i ∈ (retained A i).map (roof π a i.val) := by
    rw [retained,CentralOrbit.onto (d.onto_roof i.val) (A i.val).pf]
    exact m i trivial
  choose w y e using fun i => show ∃ v ∈ retained A i, roof π a i.val v = x i from hit i
  exact ⟨w,fun i _ => y i,funext fun i => (restrict_at w i).trans (e i)⟩

end QIso.AxisPlan

