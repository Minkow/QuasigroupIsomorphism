import Quasigroup.VectorModelRoll
import Quasigroup.VectorModelTerminal

/-! Apply the shared table to each position in one pass. The test and the resulting generator lists are independent of this optimization. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {S : List G} {e : G → I → R} {ρ : G →* Equiv.Perm I}
set_option maxHeartbeats 720000

variable {A : Type t} [AddCommGroup A]
    {K : Type l} {D : K → Type r} [∀ k, AddCommGroup (D k)]

def sweep (O : Deck I) (P : Action G I A R) (φ : ∀ k, R →+ D k) (g : G)
    (L : List (P.Points φ)) (b : P.Points φ → P.Points φ → Bool) :=
  let pairs := store O (moved P g)
  let T := fetch O (moved P g) pairs
  L.all fun x => b x (roll P φ g T (fetch_eq _ _) x)

theorem sweep_eq (O : Deck I) (P : Action G I A R) (φ : ∀ k, R →+ D k) (g : G)
    (L : List (P.Points φ)) (b : P.Points φ → P.Points φ → Bool) :
    sweep O P φ g L b = L.all (fun x => b x (g • x)) := by
  unfold sweep
  simp only [roll_eq]

open Glue Schreier
namespace Stage
variable (W : Stage G) {N : Subgroup G} {m : ℕ} (fix : W.board.Fixed N)
    (width : Small ⊤ N m) {T : List G} (gen : groupOf T = ⊤)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (test : (W.board.X → ℕ) → G → Bool) (good : test = W.equal)

def via : W.board.Answer :=
  let q : Query G := ⟨test W.board.source,test W.board.target,m⟩
  ⟨Schreier.run member (start (select member T)) [q],by
    subst test
    exact (W.finish fix width gen ok).property⟩

theorem via_eq : W.via fix width gen ok test good = W.finish fix width gen ok := by
  subst test
  rfl

end Stage

end QIso.VectorModel

