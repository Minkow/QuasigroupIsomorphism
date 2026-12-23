import Quasigroup.ComparisonStep

/-! A single-path transporter calculation. In each nonzero space
choose a nonisotropic line, or a hyperbolic pair if the form is
alternating. The finite searches are over vectors and pairs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

inductive Verdict (B : Form K V) (C : Form K W) where
  | no (miss : ¬ Equivalent B C)
  | yes (f : V ≃ₗ[K] W) (ok : B.isometry C f)

structure Computation (B : Form K V) (C : Form K W) (n : ℕ) where
  result : Verdict B C
  tests : ℕ
  cost : tests ≤ n

def empty (B : Form K V) (C : Form K W) [Subsingleton V] (n : ℕ) : Computation B C n := by
  refine ⟨?_,0,Nat.zero_le _⟩
  by_cases h : Subsingleton W
  · let f := LinearEquiv.ofSubsingleton (R := K) V W
    apply Verdict.yes f
    intro x y
    rw [Subsingleton.elim x 0,map_zero,C.zero_left,B.zero_left]
  apply Verdict.no
  rintro ⟨f,_⟩
  exact h (f.symm.injective.subsingleton)

variable [Finite K] [Finite V] [Finite W]

omit [Finite V] in
theorem exists_step {B : Form K V} {C : Form K W} (h : ¬ Subsingleton V) (field : C.σ = B.σ) : Nonempty (Peel B C) := by
  by_cases alt : B.Alternating
  · haveI := not_subsingleton_iff_nontrivial.mp h
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    obtain ⟨y,hy⟩ := B.partner hx
    exact ⟨Form.two field alt hy⟩
  unfold Form.Alternating at alt
  obtain ⟨x,hx⟩ := not_forall.mp alt
  exact ⟨Form.one field hx⟩

def search (B : Form K V) (C : Form K W) (field : C.σ = B.σ) (n : ℕ)
    (size : Nat.card V ≤ Nat.card K ^ n) : Computation B C n := by
  induction n generalizing V W with
  | zero =>
    rw [pow_zero] at size
    letI : Subsingleton V := (Nat.card_eq_one_iff_unique.mp (Nat.le_antisymm size Nat.card_pos)).1
    exact empty B C 0
  | succ n ih =>
    by_cases t : Subsingleton V
    · exact empty B C (n+1)
    let D := Classical.choice (exists_step t field)
    by_cases ok : ∃ y, D.valid y
    · let y := ok.choose
      let e := ok.choose_spec
      let a := ih D.src.reduced (D.tgt y e).reduced field (D.shrink size)
      refine ⟨?_,a.tests+1,Nat.succ_le_succ a.cost⟩
      cases a.result with
      | no miss => exact .no (mt (D.reduce y e).mp miss)
      | yes g hg => exact .yes _ (D.src.extend_iso (D.tgt y e) g hg)
    exact ⟨.no (mt D.covers ok),1,Nat.succ_pos _⟩

end QIso.Sesqui
