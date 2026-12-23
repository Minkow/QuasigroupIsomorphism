import Quasigroup.NameCacheTrace

/-! For every member of every live prefix, the independent calculation returns the required name bijection in at most 26 n³ label requests and at most n(n+1) stored pairs in total. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameCache
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts
universe u v w t
variable {G : Type u} [Group G] {I J X Y : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 310000
open NameLift NameBoard NameRounds Geometry Outline
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {j : ℕ} [Add V] [Add W] [Fintype V] [Fintype W] (A : Profile P V) (B : Profile Q W)
  (t : V ≃+ W)

theorem numeric (n k : ℕ) (m : 1 ≤ n) (u : k ≤ n) :
    firstReads n + k * nextReads n ≤ 26*n^3 := by
  refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ u) _).trans ?_
  unfold firstReads nextReads
  have a := Nat.mul_le_mul_left n m
  have b := Nat.mul_le_mul_left (n*n) m
  nlinarith

variable {l : List Axis.{u}} (a : NameBoard.Model (AddAut V) l n) (w : NameBoard.Ready n c ε)
    (law : Laws.{u} c) (h : Bounds A B n)
    (S : List (AddAut V)) (gen : groupOf S = ⊤)

theorem for_member (k : ℕ) (u : k ≤ n)
    {b : Range (AddAut V)} (p : Pass (compatible A B t) (pair A B t k) n b)
    (chosen : (loop A B t a w law h S gen k).data = .live b p)
    (x : AddAut V) (q : b.has x) :
    let r := trace A B t x k
    (∃ y, r.value = some y ∧ y.view = p.way.map x q) ∧
      r.calls ≤ 26*n^3 ∧ r.pairs ≤ (n+1)*n := by
  have d := loop_ok A B t a w law h S gen k
  rw [chosen] at d
  have m := tariff A B t h x k
  refine ⟨?_,m.1.trans (numeric _ k (by have := h.big; omega) u),
    m.2.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right u 1))⟩
  rw [result]
  exact d x q
end QIso.NameCache

