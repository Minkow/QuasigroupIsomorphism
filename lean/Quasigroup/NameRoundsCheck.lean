import Quasigroup.NameRoundsBoard
import Quasigroup.NameRoundsBounds

/-! Transport of the single three-sort board is equivalent to all six requirements of a profile match. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000
variable [Add V] [Add W] {d : A.Names ≃ B.Names} {g : V ≃+ W}

variable [Nonempty V]

theorem checked :
    (∀ z, color A z = color B (comparison d g.toEquiv z)) ↔ Match A B d g := by
  constructor
  · intro h
    obtain ⟨a⟩ := ‹Nonempty V›
    have u (i : A.Names) (x : V) :=
      (token (A := A) (B := B) (d := d) (g := g.toEquiv) i x).mp (h _)
    have v (x y : V) := (line (A := A) (B := B)
      (d := d) (g := g.toEquiv) x y).mp (h _)
    exact ⟨(u A.zero a).2.1.mp rfl,fun i => (u i a).1,
      fun x => (v x x).1,fun x y => (v x y).2,fun i x => (u i x).2.2,
      fun op i j k => (triple (g := g.toEquiv) i j k).mp (h _) op⟩
  intro m
  rintro (⟨i,j,k⟩|⟨i,a⟩|⟨a,b⟩)
  · exact (triple i j k).mpr (fun op => m.edge op i j k)
  · exact (token i a).mpr ⟨m.sizes i,m.root i,m.token i a⟩
  exact (line a b).mpr ⟨m.flag a,m.tie a b⟩

omit [Add V] [Add W] [Nonempty V] in
theorem Bounds.board [Finite V] (h : Bounds A B n) (ε : ℝ) :
    Nat.card (Board A.Names V) ≤ NameBoard.limit n ε := by
  have i : Nat.card A.Names ≤ 2^Clifford.costLog n :=
    (size A (Fintype.card α)).trans (h.source.trans (KnownBoard.binary h.big))
  have u := h.vector
  rw [Board,Nat.card_sum,Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_prod]
  have x := Nat.mul_le_mul i (Nat.mul_le_mul i i)
  have y := Nat.mul_le_mul i u
  have z := Nat.mul_le_mul u u
  rw [←pow_add,←pow_add] at x
  rw [←pow_add] at y z
  have a : (2:ℕ)^(Clifford.costLog n + (Clifford.costLog n + Clifford.costLog n)) ≤
      2^(4*Clifford.costLog n) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : (2:ℕ)^(Clifford.costLog n+2*Clifford.costLog n) ≤
      2^(4*Clifford.costLog n) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 2*Clifford.costLog n+2*Clifford.costLog n = 4*Clifford.costLog n by omega] at z
  apply le_trans _ (fits ε)
  exact (Nat.add_le_add (x.trans a) (Nat.add_le_add (y.trans b) z)).trans (by omega)

end QIso.NameRounds

