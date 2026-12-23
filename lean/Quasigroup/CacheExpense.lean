import Quasigroup.CachePass

/-! Charge one sift per input and every candidate list in every completion. A pass with no new residual is charged once per retained generator. -/
set_option autoImplicit false
namespace QIso.Sims.Cache
open Short Schreier
universe u v w
variable {A : Type u} [Group A] {G : Type v} [Group G] {X : Type w}
  [MulAction G X] [DecidableEq X] (U : List X) (b : ℕ) (f : A →* G)

def extra (g : A) (s : Record A G) : ℕ :=
  if (sift U s.2 (f g)).isNone then 0
  else volume U ((g::s.1).map f) (U.length*b) s.2

def tests : List A → ℕ
  | [] => 0
  | g::L => tests L + 1 + extra U b f g (build U b f L)

theorem charge (L : List A) {m a : ℕ} (rows : (build U b f L).2.length ≤ m)
    (kept : (build U b f L).1.length ≤ a) :
    tests U b f L ≤ L.length +
      ((build U b f L).2.length+(build U b f L).1.length)*width m a := by
  induction L with
  | nil => simp [tests,build]
  | cons g L ih =>
    rw [tests,build,extra,add,List.length_cons]
    rw [build,add] at rows kept
    split
    · rename_i h
      rw [if_pos h] at rows kept
      have t := ih rows kept
      omega
    rename_i h
    rw [if_neg h] at rows kept
    dsimp only at rows kept ⊢
    have u := ih ((grows U _ _ _).trans rows) (Nat.le_of_succ_le kept)
    have c := pass U (a := a) (by rw [List.length_map]; exact kept) _ _ rows
    rw [List.length_cons,add_mul,Nat.succ_mul]
    rw [add_mul] at u
    rw [Nat.succ_mul] at c
    omega

variable [Finite X] {U b f}
  (size : Nat.card X ≤ b) (base : Base (⊤ : Subgroup G) U)
include size base in
theorem bound (L : List A) {a : ℕ} (kept : (build U b f L).1.length ≤ a) :
    let m := U.length*b
    tests U b f L ≤ L.length + (m+a)*width m a :=
  (charge U b f L (capacity size base L) kept).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add (capacity size base L) kept)) _)

end QIso.Sims.Cache

