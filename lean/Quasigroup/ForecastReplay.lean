import Quasigroup.ForecastPointCost

/-! Only a cardinality comparison is needed on a candidate to bound the replay. The union used for the point exit excludes zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Energy
variable {X : Type s} {Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  {J : Type v} [DecidableEq Y] (S : Finset X) (H : Finset J) (D : J → Finset Y)

def candidates (m : ℕ) (H : Finset J) (D : J → Finset Y) :=
  H.biUnion (fun j => if (D j).card = m then (D j).erase 0 else ∅)

theorem candidates_bound (m : ℕ) :
    (candidates m H D).card ≤ H.card*m := by
  apply card_biUnion_le_card_mul
  intro j _
  split
  · rename_i h
    exact (card_erase_le).trans_eq h
  exact Nat.zero_le _

theorem excludes (m : ℕ) : 0 ∉ candidates m H D := by
  simp only [candidates,mem_biUnion]
  rintro ⟨j,_,v⟩
  split at v <;> simp at v

def Tiny (d : ℕ) (η : ℝ) :=
  num S ≤ pointCap d η ∧ ∃ x ∈ S, x ≠ 0

theorem replay (h : Costs T d η) (cap : H.card ≤ 2^prefixBits T) (s : Tiny S d η) :
    let L := candidates S.card H D
    num L < unitCost d η ∧ 0 ∉ L ∧
    ∃ x ∈ S, x ≠ 0 ∧ ∀ j ∈ H, ∀ e : X ≃+ Y, carries e.toEquiv S (D j) → e x ∈ L := by
  obtain ⟨a,x,m,n⟩ := s
  refine ⟨?_,excludes _ _ _,x,m,n,?_⟩
  · apply lt_of_le_of_lt _ (point_budget h)
    unfold num
    apply (Nat.cast_le (α := ℝ)).mpr (candidates_bound H D S.card) |>.trans
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast cap) a (by positivity) (by positivity)
  intro j v e z
  have k : (D j).card = S.card := Nat.cast_injective (R := ℝ) z.size
  refine mem_biUnion.mpr ⟨j,v,?_⟩
  rw [if_pos k,mem_erase]
  exact ⟨fun u => n (e.injective (u.trans (map_zero e).symm)), (z _).mpr m⟩

end QIso.Forecast

