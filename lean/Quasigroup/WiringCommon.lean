import Quasigroup.WiringOutput

/-! An arbitrary joint table on primal and dual tuples may impose the same action on all copies. Pairing marks enforce exactly this restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies
open Numbering.Paper Schreier
variable (H : Finset J) (F : Points A a → Z) (G : J → Points A a → Z)

def joint (x : Points A a) := (marks A x,F x)

def test (e : Changes A) (y : Points A a → Z) :=
  ∀ x, y (act (slots A a) (copy A a e) x) = F x

def permits (e : Changes A) := ∃ j ∈ H, test A F e (G j)

theorem imposed (y : Points A a → Z) (g : Changes A) :
    transport (slots A a) (joint A F) (copy A a g) (joint A y) ↔ test A F g y :=
  ⟨fun h x => congrArg Prod.snd (h x),fun h x => Prod.ext (invariant A g x) (h x)⟩

theorem imposed_image (y : Points A a → Z) (e : Free A a)
    (h : transport (slots A a) (joint A F) e (joint A y)) : e ∈ (copy A a).range :=
  (stabilizer A e).mp (fun x => congrArg Prod.fst (h x))

variable [Fintype I]

def Shared (T d n r : ℕ) (U : J → Program A a) :=
  Planned (slots A a) H (joint A F) (joint A ∘ G) T d n r U

theorem shared (ρ : Restriction.Enough d) (q : Panel.Range W T d η ζ)
    (cap : H.card ≤ 2^(prefixBits T/2)) (len : Fintype.card I * 2 * (a+1) ≤ T)
    (size : Bound A W d n η) (base : n ≤ 2^T) (sq : Squarefree n) :
    Exit A d η ζ (permits A H F G) ∨ ∃ U, Shared A H F G T d n (lengthCap η) U := by
  rcases Wiring.complete (slots A a) H (joint A F) (joint A ∘ G) ρ q cap
    (count.trans_le len) (slots_bound A a size) base sq with v|h
  · left
    apply project v
    rintro e ⟨j,m,b⟩
    exact ⟨j,m,(imposed A F (G j) e).mpr b⟩
  exact Or.inr h

variable {A H F G} {r : ℕ} {U : J → Program A a}
    (h : Shared A H F G T d n r U) {j : J} (m : j ∈ H)
include h m

theorem Shared.correct : (reply (compute A n (U j))).Correct (fun e => test A F e (G j)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,v⟩ := h
  intro e
  dsimp only
  rw [compute,trim_ok,← imposed]
  exact Reply.pull_correct _ (faithful A a) (v.correct m) (imposed_image A F (G j)) e

end Copies
end QIso.Wiring

