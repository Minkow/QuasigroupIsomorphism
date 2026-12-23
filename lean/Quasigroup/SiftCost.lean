import Quasigroup.SiftBuild

/-! Sum candidate lengths over the actual passes. The bound charges
the whole list even in a pass that stops at its first candidate. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

def volume (U : List X) (S : List G) : ℕ → List G → ℕ
  | 0, _ => 0
  | n+1, T => (candidates S T).length +
    match failure U S T with
    | none => 0
    | some r => volume U S n (r::T)

theorem volume_le (U : List X) (S T : List G) (n b : ℕ) (room : T.length+n ≤ b) :
    volume U S n T ≤ n * (S.length + 2*b*(b+1)) := by
  induction n generalizing T with
  | zero => simp [volume]
  | succ n ih =>
    rw [volume,count,Nat.succ_mul n,Nat.add_comm (n*_)]
    have sz : T.length ≤ b := by omega
    refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ sz) (Nat.succ_le_succ sz)) _) ?_
    cases h : failure U S T with
    | none => exact Nat.zero_le _
    | some r => exact ih _ (by rw [List.length_cons]; omega)

theorem volume_bound (U : List X) (S : List G) (b : ℕ) :
    let m := U.length*b
    volume U S m [] ≤ m * (S.length + 2*m*(m+1)) :=
  volume_le _ _ _ _ _ (by simp)

variable [Finite X] (all : ∀ x : X, x ∈ U)

include all in
theorem size : Nat.card X ≤ U.length := by
  letI := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,←Finset.card_univ]
  exact (Finset.card_le_card (show Finset.univ ⊆ U.toFinset from
    fun x _ => List.mem_toFinset.mpr (all x))).trans (List.toFinset_card_le _)

omit [Finite X] [DecidableEq X] in
theorem base_of_all [FaithfulSMul G X] (full : ∀ x : X, x ∈ U) : Base (⊤ : Subgroup G) U :=
  fun _ _ h => eq_of_smul_eq_smul (fun x => (h x (full x)).trans (one_smul G x).symm)

include all in
theorem faithful [FaithfulSMul G X] (g : G) (S : List G) :
    member U U.length g S = true ↔ g ∈ groupOf S :=
  decides (size all) (base_of_all all) _ _

end QIso.Sims
