import Quasigroup.FibrePassFilters

/-! A row test in a quotient only needs representatives of the lower factors in that row. Extending the lower tuple by identities costs no factor for unused coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchProbe
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 15200
variable {X : Type u} {M : ℕ} (s : C.Split) (j : V.Strip a)

abbrev Row (C : Call V a b O) (j : V.Strip a) := Tuple C.K j.val

def low (x : Tuple (lower C.K) j.val) :=
  C.D.shift (product (incl C.K) (System.extend j.val x))

theorem holds (x : Tuple (lower C.K) j.val) : s.q (low j x) = 1 :=
  (s.L.kernel_eq _).mpr ⟨_,rfl⟩

theorem fill (g : C.H) :
    s.top.B.ok (s.q g) j ↔
      ∃ x : Tuple (lower C.K) j.val, C.B.ok (g*low j x) j := by
  constructor
  · rintro ⟨h,e,u⟩
    obtain ⟨x,d⟩ := (s.L.kernel_eq (g⁻¹*h)).mp (by rw [map_mul,map_inv,e,inv_mul_cancel])
    have z := show C.B.ok (g*C.D.shift (product (incl C.K) x)) j by
      rwa [d,mul_inv_cancel_left]
    refine ⟨read _ j.val x,BatchSlice.same C.localRows g j _ _ ?_ z⟩
    funext i
    change (x i.val).val = (System.extend j.val (read _ j.val x) i.val).val
    rw [System.extend,dif_pos i.property]
    rfl
  rintro ⟨x,u⟩
  exact ⟨_,by rw [map_mul,holds s j,mul_one],u⟩

theorem split :
    Nat.card (Row C j) =
      Nat.card (Row s.top j) * Nat.card (Tuple (lower C.K) j.val) := by
  rw [Row,Row,Tuple,Tuple,Tuple,Nat.card_pi,Nat.card_pi,Nat.card_pi,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (layer C.K i.val).card_eq_card_quotient_mul_card_subgroup

end QIso.BatchProbe

