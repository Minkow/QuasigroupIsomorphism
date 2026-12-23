import Quasigroup.SearchEvent

/-! At most b+1 iterations are needed while the free subgroup is
fixed. Test its generators in the source presentation throughout the pass. -/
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

open Linear
variable [Finite J] [Finite G] [Finite Q] [IsSolvable Q] [Finite M] [Nontrivial M]
    (d : Stage s π R T) (rep : s.image V = π.ker)
    (sur : Function.Surjective π) (size : Cross.Small M p a)
    (free : FreeOn ρ π.ker) (bound : Nat.card π.ker ≤ N)
    (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ π.ker)

def Source.pass (s : Source J G b) (test : G → Bool) (N a : ℕ) (V : List J) :
    ℕ → List J → Option (List J)
  | 0,_ => none
  | k+1,T =>
    match s.event test N a V T with
    | .stop => none
    | .grow W => some W
    | .cut Y => pass s test N a V k Y

def Conclusion (s : Source J G b) (π : G →* Q) (a : ℕ) : Option (List J) → Prop
  | none => Nat.card Q ≤ (a*a)^10
  | some W => Growth s π.ker W

include d rep sur size free bound ok in
theorem pass_ok (k : ℕ) (room : Nat.card (groupOf T) < 2^k) :
    Conclusion s π a (s.pass test N a V k T) := by
  induction k generalizing R T with
  | zero => exact False.elim ((not_lt_of_ge (Nat.card_pos (α := groupOf T))) room)
  | succ k ih =>
    have h := event_ok d rep sur size free bound test ok
    rw [Source.pass]
    cases e : s.event test N a V T with
    | stop => rw [e] at h; exact h
    | grow W => rw [e] at h; exact h
    | cut Y =>
      rw [e,Event.Valid] at h
      obtain ⟨less,A,next⟩ := h
      rw [pow_succ'] at room
      exact ih next (Nat.lt_of_mul_lt_mul_left ((Short.doubles less).trans_lt room))

def Source.round (s : Source J G b) (V : List J) (N a : ℕ) :=
  s.pass (s.memberOf V N) N a V (b+1) (s.central N s.gens V)

include rep sur size free bound in
theorem round_ok (ab : π.ker ≤ cent π.ker) :
    Conclusion s π a (s.round V N a) := by
  have t := start_stage rep ab bound
  have mem : ∀ x, s.memberOf V N x = true ↔ x ∈ π.ker := by
    intro x
    rw [s.memberOf_iff (rep ▸ bound : Nat.card (s.image V) ≤ N),rep]
  exact pass_ok t rep sur size free bound _ mem _
    ((Subgroup.card_le_card_group _).trans_lt s.room)

end QIso.Soluble.Search
