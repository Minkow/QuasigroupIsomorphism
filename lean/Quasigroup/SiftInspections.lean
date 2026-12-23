import Quasigroup.SiftReader

/-! Count potential representative-list reads in strong table construction, following the first failed sift in each pass. An unsuccessful lookup is charged for all its entries. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {U : List X} {b k n q : ℕ}

def inspections (U : List X) (T : List G) : List G → ℕ
  | [] => 0
  | x::L => reads U T x + match sift U T x with
    | none => inspections U T L
    | some _ => 0

def construction (U : List X) (S : List G) : ℕ → List G → ℕ
  | 0, _ => 0
  | n+1, T =>
    inspections U T (candidates S T) + match failure U S T with
    | none => 0
    | some r => construction U S n (r::T)

def perSift (points slots : ℕ) := points*(2*slots+1)

theorem inspection_bound (len : T.length ≤ k) (U : List X) (L : List G) :
    inspections U T L ≤ L.length * perSift U.length k := by
  induction L with
  | nil => simp [inspections]
  | cons x L ih =>
    rw [inspections,List.length_cons,Nat.succ_mul,add_comm (L.length*_)]
    apply Nat.add_le_add ((reads_le _ _ _).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ len) _)))
    cases sift U T x with
    | none => exact ih
    | some y => exact Nat.zero_le _

theorem construction_bound (room : T.length+n ≤ k) (U : List X) (S : List G) :
    construction U S n T ≤ volume U S n T * perSift U.length k := by
  induction n generalizing T with
  | zero => simp [volume,construction]
  | succ n ih =>
    rw [construction,volume,Nat.add_mul]
    apply Nat.add_le_add (inspection_bound (by omega : T.length ≤ k) _ _)
    cases failure U S T with
    | none => exact Nat.zero_le _
    | some r => exact ih (by rw [List.length_cons]; omega)

def buildCost (U : List X) (b : ℕ) (S : List G) := construction U S (U.length*b) []

def perBuild (points slots q : ℕ) :=
  slots*(q+2*slots*(slots+1)) * perSift points slots

theorem build_bound (len : S.length ≤ q) (U : List X) (b : ℕ) :
    buildCost U b S ≤ perBuild U.length (U.length*b) q := by
  let k := U.length*b
  apply (construction_bound (show ([]:List G).length + k ≤ k by simp) _ _).trans
  exact Nat.mul_le_mul_right _ ((volume_bound _ _ _).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right len _)))

end QIso.Sims

