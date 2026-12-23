import Quasigroup.TerminalBoard

/-! A complete reference reduction given the normal series, an
epimorphism at the last stage and two faithful permutation bases.
Both whole-quotient searches and second-factor searches here may
be expensive. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue
universe u v w s
variable {G : Type u} [Group G]

namespace Board
variable {H N : Subgroup G} {b : Board G} {e : ℕ}

variable {F C : Type u} [Group F] [Group C] (π : G →* F × C)
    (onto : Function.Surjective π) (kernel : π.ker ≤ N) (fix : b.Fixed N)

variable {X : Type v} {Z : Type w} [MulAction C X] [MulAction G Z]
  [DecidableEq X] [DecidableEq Z] [Finite X] [Finite Z]
  (U : List X) (V : List Z) (m n : ℕ)
  (sx : Nat.card X ≤ m) (sz : Nat.card Z ≤ n)
  (bc : Sims.Base (⊤ : Subgroup C) U) (bg : Sims.Base (⊤ : Subgroup G) V)
  (T : List G) (gen : groupOf T = ⊤)

def atProduct : b.Answer := by
  letI := byRight (b := b) (descends π onto kernel fix).choose
  let f := (MonoidHom.snd F C).comp π
  let L : List b.X := Finset.univ.toList
  let data : Coupled.Methods G C b.X ℕ := Coupled.direct f U V m n L
  have ready : Ready π onto kernel fix data :=
    Coupled.reference f U V m n sx sz bc bg (fun _ => by simp [L])
  exact terminal π onto kernel fix _ (Sims.decides sz bg) T gen data ready

variable [Finite G] {t : ℕ} (p : Series e ⊥ N t)

def through (b : Board G) : b.Answer :=
  let route := p.start _ (Sims.decides sz bg) b
  route.reference (fun _ k => atProduct π onto kernel k U V m n sx sz bc bg T gen)

theorem through_correct (b : Board G) {D : ℕ} (init : b.weight e ≤ 2^D) :
    let r := p.start _ (Sims.decides sz bg) b
    let ans := through π onto kernel U V m n sx sz bc bg T gen p b
    r.last.Fixed N ∧ r.last.degree ≤ 2^(D*9^t) ∧
      (reply ans.val).Correct (fun g => ∀ x, b.source x = b.target (g • x)) := by
  intro r ans
  exact ⟨r.fixed,r.bit_bound init,ans.property⟩

end Board
end QIso.Shifts
