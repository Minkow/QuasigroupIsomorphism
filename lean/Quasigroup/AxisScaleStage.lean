import Quasigroup.AxisScaleProject

/-! Run the measured solver on the actual residual equation. A pulled-back action gives precisely the original solution set after projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Glue Glue.Active Gluing Finset Module
universe u
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : V.Names → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {L : V.Equations 3 (ZMod p) E} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

variable [DecidableEq α] [∀ i, Finite (E i)] (d₀ : ℕ) {d a h : ℕ}

open AxisScreen Short FibreResidual FibreWindow Glue.Family
variable [Subsingleton (E V.zero)] (keep : Retained L) (small : Fintype.card α ≤ 2^d)
    (low : ∀ i ∈ V.active, Nat.card (E i) ≤ 2^a) (room : 3*(2*h+1) ≤ d₀)

variable [Finite G] {w : Space L.D} (s : Stage U S d₀ w)
    {J : Type u} [Group J] [Finite J] (f : J →* U.answer S d₀) (onto : Function.Surjective f)
    (A : FibreAction.Board (U.answer S d₀)) (faithful : A.Based)
    (T : List J) (gen : groupOf T = ⊤) {b e : ℕ}

def resolve (r : Paid ((perm U S d₀).comp f) p d a h b e) : Counted s.fibre b e := by
  letI := effect U S d₀
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  letI : Finite (Space L.D ⧸ Image L) := Finite.of_surjective _ (Image L).mkQ_surjective
  letI : Finite (Rest L d₀) := Finite.of_injective (fun y : Rest L d₀ => y.val) Subtype.val_injective
  let P := patch U S d₀
  let v := U.residualTarget S d₀ s.first w s.ok
  let q := execute f (perm U S d₀) onto A faithful T gen (sectionMap U S d₀) P v r
    (fun t ht => (test_iff t).mp (residual U S d₀ keep small low room ht))
  refine ⟨⟨q.state,?_,q.thin⟩,q.count,q.bill⟩
  intro g
  have eq : P.error g = U.value S d₀ g := (P.legal_iff g _).mp rfl
  exact (congrArg (fun a => a = v) eq.symm).to_iff.trans (q.ok g)

end QIso.AxisScale

