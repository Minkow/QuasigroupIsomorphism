import Quasigroup.CoverBounds
import Quasigroup.LiftedColors

/-! Quantitative separation for actual bases. The upper bound on
the sum of local classes appears only in proofs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Cover
variable {ι : Type u} {C W : ι → Type u} [∀ i, Group (C i)] [∀ i, Group (W i)]
    (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i)

variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]

namespace Local
open Shifts Short Schreier
variable {π z} {A : Finset ℕ} {c : ι → ℕ} (h : Local π z A c) [IsSolvable π.ker]
  {d : ℕ} {X : Type v} {Y : Type w} [Finite X] [Finite Y]
  [MulAction (∀ i, C i) X] [MulAction G Y] [DecidableEq X] [DecidableEq Y]
  {U : List X} {V : List Y} {m : ℕ}
  (sizeC : Nat.card X ≤ m) (sizeG : Nat.card Y ≤ d)
  (baseC : Sims.Base (⊤ : Subgroup (∀ i, C i)) U) (baseG : Sims.Base (⊤ : Subgroup G) V)
  {S : List G} (gen : groupOf S = ⊤)
  (cap : Cap A d) (a : Board G)

def lengthCap (n : ℕ) := n.log2 + 2

theorem ceiling (n : ℕ) : 9^lengthCap n ≤ 81*(n+1)^4 := by
  have q : 2^n.log2 ≤ n+1 := by
    by_cases z : n = 0
    · subst n; decide
    exact (Nat.log2_self_le z).trans (Nat.le_succ _)
  calc
    _ = 81*9^n.log2 := by rw [lengthCap,pow_add,mul_comm]; rfl
    _ ≤ 81*(2^4)^n.log2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 81*(2^n.log2)^4 := by rw [←pow_mul,Nat.mul_comm 4,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q _)

omit [DecidableEq Y] in
include h sizeG baseG in
theorem start : Endpoint π (budget d V) (lengthCap (∑ i, c i)) A :=
  h.endpoint (baseG.room sizeG) Nat.lt_log2_self

def route : Board.Route a (removed π (budget d V)) (A.card*d)
    (height π U V m d (budget d V) S) :=
  adapt sizeC sizeG baseC baseG gen cap a (h.start sizeG baseG)

include h sizeC sizeG baseC baseG gen in
theorem bounded :
    height π U V m d (budget d V) S ≤ lengthCap (∑ i, c i) :=
  (h.start sizeG baseG).height_bound sizeC sizeG baseC baseG gen (baseG.room sizeG)

theorem positions {D : ℕ} (init : a.weight (A.card*d) ≤ 2^D) :
    let r := h.route sizeC sizeG baseC baseG gen cap a
    r.last.Fixed (removed π (budget d V)) ∧
      r.last.degree ≤ 2^(D*(81*((∑ i, c i)+1)^4)) := by
  intro r
  have p := (Nat.pow_le_pow_right (by decide : 0 < 9)
    (h.bounded sizeC sizeG baseC baseG gen)).trans (ceiling _)
  exact ⟨r.fixed,(r.bit_bound init).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D p))⟩

def reduce :
    let r := h.route sizeC sizeG baseC baseG gen cap a
    ∀ test, ByLists π U V m d (budget d V) S r.last test → r.need → a.Answer :=
  (h.start sizeG baseG).usingLists sizeC sizeG baseC baseG gen (baseG.room sizeG)
    (h.route sizeC sizeG baseC baseG gen cap a)

def reference : a.Answer :=
  let j := h.start sizeG baseG
  let k := (j.actual sizeC sizeG baseC baseG gen (baseG.room sizeG)).1
  k.transport sizeC sizeG baseC baseG gen (baseG.room sizeG) cap a

theorem correct :
    (reply (h.reference sizeC sizeG baseC baseG gen cap a).val).Correct a.Match :=
  (h.reference sizeC sizeG baseC baseG gen cap a).property

end Local

end Cover
end QIso.Separation
