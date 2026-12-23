import Supplement.ClassicalForms
import Quasigroup.WittRecover

/-!
# Dimensions, signs and the characteristic-two boundary

The signs of the even orthogonal rows are distinguished using totally
singular subspaces of half the dimension. A subspace isotropic only for the
polar form is insufficient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Sesqui Polar
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

private theorem even_aux [Finite V] (n : ℕ) (O : Model K V) (alt : O.B.Alternating)
    (plain : O.marked = false) (bound : finrank K V ≤ n) :
    Even (finrank K V) := by
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases z : finrank K V = 0
    · rw [z]
      exact ⟨0,rfl⟩
    letI : FiniteDimensional K V := Module.Finite.of_finite
    letI : Nontrivial V := finrank_pos_iff.mp (Nat.pos_of_ne_zero z)
    obtain ⟨x,nx⟩ := exists_ne (0 : V)
    obtain ⟨y,hy⟩ := O.unit nx
    have q (v : V) : O.q v = 0 := by rw [(O.plain plain).1]; rfl
    let P : Pair O := ⟨x,y,alt x,alt y,hy,q x,q y⟩
    have d := P.rank
    obtain ⟨k,hk⟩ := ih (finrank K P.part.rest) (by omega)
      P.residual (fun v => alt v.val) plain le_rfl
    exact ⟨k+1,by omega⟩

/-- Peeling hyperbolic pairs proves parity, including over fields of order two. -/
theorem alternating_even [Finite V] (B : Form K V) (h : B.Alternating) :
    Even (finrank K V) := by
  by_cases z : finrank K V = 0
  · rw [z]
    exact ⟨0,rfl⟩
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (Nat.pos_of_ne_zero z)
  let m : Model K V := {
    s := Symmetry.structureOf B
    B := B
    q := 0
    marked := false
    twist := rfl
    sign := (neg_neg _).symm
    plain := fun _ => ⟨rfl,fun x => ⟨0,by rw [h x,map_zero]; simp⟩⟩
    extra := fun e => by contradiction }
  exact even_aux (finrank K V) m h rfl le_rfl

theorem QuadraticData.diagonal {B : Form K V} {q : V → K} (h : QuadraticData B q)
    (x : V) : B x x = 2 * q x := by
  have r := h.homogeneous (1+1) x
  rw [add_smul,one_smul,h.polar] at r
  linear_combination r

theorem QuadraticData.even_of_two [Finite V] {B : Form K V} {q : V → K}
    (h : QuadraticData B q) (two : (2 : K) = 0) : Even (finrank K V) :=
  alternating_even B (fun x => by rw [h.diagonal,two,zero_mul])

inductive Family
  | linear | unitary | symplectic | oddOrthogonal | plus | minus
  deriving DecidableEq

def Split (K : Type u) [Field K] [Module K V] (q : V → K) : Prop :=
  ∃ D : Submodule K V, 2 * finrank K D = finrank K V ∧ ∀ x ∈ D, q x = 0

/-- The hypotheses for the rows in the classical identification theorem.
The field size in the unitary row is the matrix field size. -/
inductive Row (K V : Type u) [Field K] [AddCommGroup V] [Module K V] :
    Subgroup (V ≃ₗ[K] V) → Family → Prop
  | linear : Row K V ⊤ .linear
  | unitary (B : Form K V) (nonid : ∃ c, B.σ c ≠ c) (inv : ∀ c, B.σ (B.σ c) = c)
      (hermitian : B.ε = 1) : Row K V B.iso .unitary
  | symplectic (B : Form K V) (id : ∀ c, B.σ c = c) (alt : B.Alternating)
      (even : Even (finrank K V)) : Row K V B.iso .symplectic
  | odd (B : Form K V) (q : V → K) (data : QuadraticData B q)
      (odd : ¬ Even (finrank K V)) (char : (2 : K) ≠ 0) :
      Row K V (quadraticGroup K q) .oddOrthogonal
  | plus (B : Form K V) (q : V → K) (data : QuadraticData B q)
      (even : Even (finrank K V)) (split : Split K q) :
      Row K V (quadraticGroup K q) .plus
  | minus (B : Form K V) (q : V → K) (data : QuadraticData B q)
      (even : Even (finrank K V)) (nonsplit : ¬ Split K q) :
      Row K V (quadraticGroup K q) .minus

theorem Classical.row [Finite V] {J : Subgroup (V ≃ₗ[K] V)} (s : Classical K V J) :
    ∃ f, Row K V J f := by
  cases s with
  | linear => exact ⟨_, .linear⟩
  | unitary b n i h => exact ⟨_, .unitary b n i h⟩
  | symplectic b i a => exact ⟨_, .symplectic b i a (alternating_even b a)⟩
  | orthogonal b q d =>
    by_cases e : Even (finrank K V)
    · by_cases s : Split K q
      · exact ⟨_, .plus b q d e s⟩
      exact ⟨_, .minus b q d e s⟩
    exact ⟨_, .odd b q d e (fun two => e (d.even_of_two two))⟩

end QIso.Supplement
