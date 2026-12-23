import Quasigroup.FibreLiftRecover

/-! A correct projected answer gives a correct list answer in the group before projection. Count exactly one translated lift per projected generator and one representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLift
open Short Glue Schreier
universe u v w t r
variable {H : Type u} [Group H] {G : Type v} [Group G] {π : H →* G} {P : Set H}
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 15200

variable (d : Data π P) (q : State G) (h : (reply q).Correct (fun x => x ∈ π '' P))

theorem restored : (reply (restore d q h)).Correct (fun x => x ∈ P) := by
  cases q with
  | none =>
    intro x
    exact ⟨fun hx => (h (π x)).mp ⟨x,hx,rfl⟩,False.elim⟩
  | some z =>
    obtain ⟨y,L⟩ := z
    have e : π '' P = coset y (groupOf L) := Set.ext h
    exact Set.ext_iff.mp (recover d e)

def width {T : Type*} : State T → ℕ
  | none => 0
  | some (_,L) => L.length

def visits {T : Type*} : State T → ℕ
  | none => 0
  | some (_,L) => L.length+1

theorem width_le {c : ℕ} (bound : ∀ r hr, (d.extra r hr).length ≤ c) :
    width (restore d q h) ≤ width q + c := by
  cases q with
  | none => exact Nat.zero_le _
  | some z =>
    obtain ⟨y,L⟩ := z
    have e : π '' P = coset y (groupOf L) := Set.ext h
    change (all d e).length ≤ L.length+c
    rw [count]
    exact Nat.add_le_add_left (bound _ _) _

end QIso.FibreLift

