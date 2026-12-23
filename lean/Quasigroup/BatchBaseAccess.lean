import Quasigroup.BatchBaseAction

/-! Build both the subgroup color solver and its membership test on the actual plan. The bound on the new vector axis follows from the combined volume. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBase
open Equiv Short Schreier Glue Geometry Outline Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c k l : ℕ} {R : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 380000
open Follow
variable {v : Axis.{u}} {W : Type u} [Add W]
    {A : Profile P v.V} {B : Profile Q W} (a : Place A H H') (b : Place B K K')
    (o : Sheet H K) (p : Plan A B (a.gate b o))
variable (w : NameBoard.Ready n c ε) (law : KnownBoard.Laws.{u} c)
    (ambient : Fintype.card δ ≤ n) (room : Carry.volume (v::R) ≤ 2 * Real.logb 2 n)
    (t : PointCode.Record o R (Follow.price n (PrimeCuts.tableZ n ε)))

include a ambient in
theorem carrier : Nat.card α ≤ n := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_injective a.i a.i.injective).trans ambient

include a w ambient room in
theorem degree : Nat.card (Domain A) ≤ n+n^2 := by
  have x : Nat.card A.Root ≤ n := (Nat.card_le_card_of_injective _
    Subtype.val_injective).trans (carrier a ambient)
  have r : Carry.volume [v] ≤ 2 * Real.logb 2 n := by
    change Entropy.Window.logOrder v.V + 0 ≤ _
    exact (add_le_add (le_refl _) (volume_nonneg R)).trans room
  have u := KnownBoard.base_size (by have := w.core.big; omega) x r
  rw [KnownBoard.Domain,Nat.card_sum,KnownBoard.volume,orders,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one] at u
  rwa [Domain,Nat.card_sum]

def access : BatchWalk.Access p.GroupOf n c ε := by
  letI := action a b o p
  let m := model a b o p law ambient room t
  have h := degree a w ambient room
  exact m.access w law (points (Domain A)) (based a b o p) h ((length _).trans_le h)

def member : p.GroupOf → List p.GroupOf → Bool :=
  letI := action a b o p
  Sims.member (points (Domain A)) (Nat.card (Domain A))

omit [Fintype δ] in
theorem member_iff (g : p.GroupOf) (L : List p.GroupOf) :
    member a b o p g L = true ↔ g ∈ groupOf L := by
  letI := action a b o p
  exact Sims.decides le_rfl (based a b o p) g L

end QIso.BatchBase

