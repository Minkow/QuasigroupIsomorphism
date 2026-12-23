import Quasigroup.ExplicitPositionTerminal
import Quasigroup.SeparationRoute

/-! Construct the route from the original generator list and bases. The upper bound on the number of final positions needs only the sum of local class bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
open Shifts
open Separation
variable {I : Type v} [Fintype I] {A : I → Axis.{u}} {G : Type w} [Group G]
    {a n d m : ℕ} {Y : Type z} [MulAction G Y] [Finite Y] [DecidableEq Y] {V : List Y}
    {ι : Type w} {C : ι → Type w} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {P : Finset ℕ} {t : ℕ}
    [Finite G]

structure Schedule (π : G →* ∀ i, C i) (P : Finset ℕ) (t : ℕ) : Prop where
  arrive : ∀ k, Nat.card G < 2^(k+1) → Endpoint π k (Cover.Local.lengthCap t) P

namespace Uniform
variable (L : Uniform.{u,v,w,w} (∀ i, C i) A a n) (b : Budget A a d)
    (h : Schedule π P t) (sz : Nat.card Y ≤ m) (baseG : Sims.Base (⊤ : Subgroup G) V)
    {S : List G} (gen : groupOf S = ⊤) (cap : Cap P m) (B : Board G)

def route :=
  letI := L.act
  adapt (le_refl (Nat.card (Tuple A))) sz L.base baseG gen cap B (h.arrive _ (baseG.room sz))

variable {D : ℕ} (init : B.weight (P.card*m) ≤ 2^D)
    (room : 2^(D*(81*(t+1)^4)) ≤ n)

include init room in
theorem last : (L.route h sz baseG gen cap B).last.degree ≤ n := by
  letI := L.act
  have j := (h.arrive _ (baseG.room sz)).height_bound
    (le_refl (Nat.card (Tuple A))) sz L.base baseG gen (baseG.room sz)
  have p := (Nat.pow_le_pow_right (by decide : 0 < 9) j).trans (Cover.Local.ceiling _)
  exact ((L.route h sz baseG gen cap B).bit_bound init).trans
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left D p)).trans room)

abbrev Options :=
  let r := L.route h sz baseG gen cap B
  let f := (h.arrive _ (baseG.room sz)).full
  let γ := paired π (finalPart G (budget m V))
  L.Inputs b γ (onto π _ f) (kernel π _).le r (L.last h sz baseG gen cap B init room) × r.need

def standard : L.Options b h sz baseG gen cap B init room :=
  ⟨L.reference b _ _ _ _ _,(L.route h sz baseG gen cap B).slow⟩

def compute (w : L.Options b h sz baseG gen cap B init room) : B.Answer :=
  L.restore b (paired π (finalPart G (budget m V)))
    (onto π _ (h.arrive _ (baseG.room sz)).full) (kernel π _).le (L.route h sz baseG gen cap B)
    (L.last h sz baseG gen cap B init room) sz baseG gen w.1 w.2

theorem valid (w : L.Options b h sz baseG gen cap B init room) :
    (reply (L.compute b h sz baseG gen cap B init room w).val).Correct B.Match :=
  (L.compute b h sz baseG gen cap B init room w).property

end Uniform

end QIso.ExplicitPosition

