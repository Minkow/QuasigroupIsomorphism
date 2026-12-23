import Quasigroup.SearchPass

/-! One pass returns an explicit larger abelian normal subgroup or
certifies that the acting group itself is small enough to enumerate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

variable {s : Source J G b}

variable [Finite J] [Finite G] [IsSolvable G] [Finite M] [Nontrivial M]

structure Free (s : Source J G b) (ρ : Rep G M) (V : List J) : Prop where
  normal : (s.image V).Normal
  ab : s.image V ≤ cent (s.image V)
  action : FreeOn ρ (s.image V)
  short : V.length ≤ b

omit [Finite J] [Finite G] [IsSolvable G] [Finite M] [Nontrivial M] in
theorem begin_free (s : Source J G b) (ρ : Rep G M) : Free s ρ [] := by
  have z : s.image [] = ⊥ := by
    rw [Source.image,groupOf]
    simp
  refine ⟨?_,?_,?_,Nat.zero_le _⟩
  · rw [z]; infer_instance
  · rw [z]; exact bot_le
  intro g m ne
  rw [z,Subgroup.mem_bot] at m
  exact (ne m).elim

variable (f : Free s ρ V) (size : Cross.Small M p a) (cycle : Powers ρ N)

def PassResult (s : Source J G b) (V : List J) (N a : ℕ) : Option (List J) → Prop
  | none => Nat.card G ≤ (a*a)^10 * N
  | some W => Growth s (s.image V) W

omit [Finite J] [IsSolvable G] in
include f cycle in
theorem free_size : Nat.card (s.image V) ≤ N :=
  f.action.size cycle (commuting f.ab)

include f cycle size in
theorem result :
    PassResult s V N a (s.round V N a) := by
  letI := f.normal
  let π := QuotientGroup.mk' (s.image V)
  have eq : s.image V = π.ker := (QuotientGroup.ker_mk' _).symm
  have low := free_size f cycle
  have t := round_ok eq (QuotientGroup.mk'_surjective _) size
    (ρ := ρ) (by rw [←eq]; exact f.action) (N := N) (by rw [←eq]; exact low)
    (by rw [←eq]; exact f.ab)
  cases e : s.round V N a with
  | none =>
    rw [e,Conclusion] at t
    change Nat.card G ≤ _
    rw [(s.image V).card_eq_card_quotient_mul_card_subgroup]
    exact Nat.mul_le_mul t low
  | some W =>
    rw [e,Conclusion,←eq] at t
    exact t

end QIso.Soluble.Search
