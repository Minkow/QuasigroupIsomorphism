import Quasigroup.JointFilterBased

/-! A faithful permutation representation on the disjoint union provides both bases for a two-coordinate intersection. The size bound can be the order of a single factor. -/
set_option autoImplicit false
namespace QIso.JointFilter
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {H : Type v} [Group H] {I : Type w}
variable {X : Type z} [MulAction G X]

def two (M X : Type*) [Group M] [MulAction M X] : MulAction (M × M) (Bool × X) where
  smul g t := (t.1, (if t.1 then g.1 else g.2) • t.2)
  one_smul t := by
    change (t.1,(if t.1 then (1:M) else 1) • t.2) = t
    simp
  mul_smul g h t := by
    change (t.1,(if t.1 then g.1*h.1 else g.2*h.2) • t.2) =
      (t.1,(if t.1 then g.1 else g.2) • (if t.1 then h.1 else h.2) • t.2)
    cases t.1 <;> simp [mul_smul]

attribute [local instance] two

def twice (B : List X) := [true,false].product B

theorem twice_base {B : List X} (h : Sims.Base (⊤ : Subgroup G) B) :
    Sims.Base (⊤ : Subgroup (Double G)) (twice B) := by
  intro g _ f
  refine Prod.ext (h g.1 (Subgroup.mem_top _) ?_) (h g.2 (Subgroup.mem_top _) ?_)
  · intro x m
    exact congrArg Prod.snd (f (true,x) (List.mem_product.mpr ⟨by simp,m⟩))
  intro x m
  exact congrArg Prod.snd (f (false,x) (List.mem_product.mpr ⟨by simp,m⟩))

def atBit : Bool → Double G →* G
  | true => MonoidHom.fst G G
  | false => MonoidHom.snd G G

def pair [DecidableEq X] [DecidableEq G] (B : List X) (n k : ℕ) (L : List Bool) :=
  based (G := Double G) (K := fun _ => G) atBit (twice (twice B))
    (Y := fun _ => Bool × X) (fun _ => twice B) (4*n) (fun _ => 2*n) (fun _ => direct k) L

theorem pair_correct [DecidableEq X] [DecidableEq G] [Finite G] [Finite X]
    {B : List X} (base : Sims.Base (⊤ : Subgroup G) B)
    {n k : ℕ} (sx : Nat.card X ≤ n) (sg : Nat.card G ≤ k)
    {L : List Bool} (f : true ∈ L) (s : false ∈ L) (u v : State (Double G)) :
    (reply (pair B n k L u v)).Correct
      (fun g => (reply u).denotes g ∧ (reply v).denotes g) := by
  have a : Nat.card (Bool × X) ≤ 2*n := by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
    exact Nat.mul_le_mul_left _ sx
  have b : Nat.card (Bool × Bool × X) ≤ 4*n := by
    rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
    omega
  exact by_order (G := Double G) (K := fun _ => G) atBit _ (Y := fun _ => Bool × X)
    (fun _ => twice B) _ (fun _ => 2*n) b (fun _ => a)
    (twice_base (twice_base base)) (fun _ => twice_base base)
    L (fun _ _ h => Prod.ext (h _ f) (h _ s)) (fun _ => k) (fun _ => sg) u v

end QIso.JointFilter

