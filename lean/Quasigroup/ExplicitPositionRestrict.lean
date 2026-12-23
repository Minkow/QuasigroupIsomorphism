import Quasigroup.ExplicitPositionCover

/-! Pull the answer back to the exact residual coset. The support scan may use that subgroup itself. The target coloring absorbs the offset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {C : Type w} [Group C]
    {X : Type z} [MulAction C X] {Z : Type t} {d a : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
namespace Model
variable [Fintype I] (M : Model C X A a) (T : ∀ i, MatrixMeet.Solver (A i))
    (r : C) (S : List C) (c e : X → Z)

def lift (t : State (Changes A)) :=
  Records.shift r (MatrixMeet.restrict A T M.rep 1 S t)

def charge (t : State (Changes A)) :=
  (MatrixMeet.joined A T (start (S.map M.rep)) (Records.shift (M.rep 1)⁻¹ t)).2

theorem charge_bound (t : State (Changes A)) :
    M.charge T S t ≤ ∑ i, (Nat.card (A i).V)^10 :=
  MatrixMeet.bound _ _ _ _

theorem short (v : Nat.card (Tuple A) ≤ 2^d) {t : State (Changes A)} {u : C} {L : List C}
    (h : M.lift T r S t = some (u,L)) : L.length ≤ d^2 := by
  unfold lift at h
  generalize k : MatrixMeet.restrict A T M.rep 1 S t = q at h
  match q with
  | none => contradiction
  | some (w,U) =>
    have eq : U = L := (Prod.mk.inj (Option.some.inj h)).2
    rw [←eq]
    exact MatrixMeet.length_out _ _ _ v k

def residual (g : C) := g ∈ coset r (groupOf S) ∧ ScalarOrbit.Matches c e g

def target := fun x => e (r • x)

theorem correct {t : State (Changes A)}
    (ok : (reply t).Correct (ScalarOrbit.Matches (M.encoded S c) (M.encoded S (target r e)))) :
    (reply (M.lift T r S t)).Correct (residual r S c e) := by
  intro g
  rw [lift,Records.shift_eq,←MatrixMeet.exact A T _ M.inj]
  change residual r S c e g ↔ (1:C)⁻¹*(r⁻¹*g) ∈ groupOf S ∧ _
  rw [inv_one,one_mul,←ok]
  exact and_congr_right fun h => (M.read_coset S r c e g h).symm

omit [Fintype I] in
theorem stabilizer {u : C} {L : List C}
    (h : (reply (some (u,L))).Correct (residual r S c e)) :
    u ∈ coset r (groupOf S) ∧ ScalarOrbit.Matches c e u ∧
      ∀ g, g ∈ groupOf L ↔ g ∈ groupOf S ∧ ScalarOrbit.Matches c c g := by
  obtain ⟨hu,he⟩ := Reply.contains h
  refine ⟨hu,he,fun g => ?_⟩
  have q := h (u*g)
  change (_ ∧ _) ↔ u⁻¹*(u*g) ∈ groupOf L at q
  rw [inv_mul_cancel_left] at q
  refine q.symm.trans (and_congr (MatrixMeet.translate (x := r) (L := S) hu g) ?_)
  exact forall_congr' fun x => by rw [mul_smul,←he]

end Model

end QIso.ExplicitPosition

