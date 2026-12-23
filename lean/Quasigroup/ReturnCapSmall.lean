import Quasigroup.ReturnCapBack

/-! Bound the reference search by the original quotient index, also inside the stabilizer returned by the next graph. -/
set_option autoImplicit false
namespace QIso.ReturnCap
open Shifts Short Schreier Glue Gluing
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {X : Type r} [Finite X] {b : ℕ}
set_option maxHeartbeats 720000

variable {N J : Subgroup G} {m : ℕ}

theorem restrict (h : Small ⊤ N m) : Small ⊤ (N.subgroupOf J) m := by
  intro T _ sep
  have e := h (T.map J.subtype) (fun _ _ => Subgroup.mem_top _) (by
    rw [List.pairwise_map]
    exact sep)
  rwa [List.length_map] at e

theorem index [Finite G] (h : N.index ≤ m) : Small ⊤ N m := by
  exact by_values (fun x : G => (x : G ⧸ N)) h
    (fun _ _ _ _ eq => QuotientGroup.eq.mp eq.symm)

theorem size [Finite G] (h : Nat.card G ≤ m) : Small ⊤ N m :=
  index ((Nat.le_of_dvd Nat.card_pos N.index_dvd_card).trans h)

end QIso.ReturnCap

