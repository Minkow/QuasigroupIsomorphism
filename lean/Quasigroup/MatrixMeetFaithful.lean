import Quasigroup.MatrixMeetConclusion
import Quasigroup.SiftEmbedding

/-! One base and no kernel generators suffice to translate an answer back through any faithful representation of the residual group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
open Wiring
variable {I : Type v} (A : I → Axis.{u})
attribute [local instance] double
variable {d : ℕ}
variable [Fintype I] (T : ∀ i, Solver (A i))
variable {C : Type w} [Group C] (π : C →* Changes A)

def first := (base A).map Prod.fst

theorem first_ok : Sims.Base (⊤ : Subgroup (Changes A)) (first A) := by
  intro g _ h
  have e : (g,(1:Changes A)) = 1 := by
    apply base_ok A _ (Subgroup.mem_top _)
    intro z m
    exact Prod.ext (h z.1 (List.mem_map.mpr ⟨z,m,rfl⟩)) (one_smul (Changes A) z.2)
  exact congrArg Prod.fst e

theorem first_short (v : Nat.card (Tuple A) ≤ 2^d) : (first A).length ≤ 2*d := by
  rw [first,List.length_map,base_length]
  exact Nat.mul_le_mul_left _ (dimensions_le A v)

def back := Sims.embedded π (first A) (Nat.card (Tuple A))

theorem back_ok (inj : Function.Injective π) (S : List C) :
    Sims.Exact (back A π S) π S :=
  Sims.embedded_exact _ _ le_rfl inj (first_ok A) _

def normalized (r : C) (S : List C) (t : State (Changes A)) :=
  intersect A T (start (S.map π)) (Records.shift (π r)⁻¹ t)

def restrict (r : C) (S : List C) (t : State (Changes A)) :=
  Records.shift r ((back A π S).pull (normalized A T π r S t))

theorem exact (inj : Function.Injective π) (r : C) (S : List C) (t : State (Changes A)) :
    (reply (restrict A T π r S t)).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ (reply t).denotes (π g)) := by
  have z : (reply (normalized A T π r S t)).Correct
      (fun x => x ∈ groupOf (S.map π) ∧ (reply t).denotes (π r * x)) := by
    intro x
    rw [normalized,←correct]
    dsimp only
    rw [Records.shift_eq,inv_inv]
    change _ ↔ (1:Changes A)⁻¹*x ∈ groupOf (S.map π) ∧ _
    rw [inv_one,one_mul]
  intro g
  rw [restrict,←(back_ok A π inj S).shifted (P := fun x => (reply t).denotes (π r * x)) r z]
  dsimp only
  rw [map_mul,map_inv,mul_inv_cancel_left]

theorem length_out (v : Nat.card (Tuple A) ≤ 2^d) {r u : C} {S L : List C}
    {t : State (Changes A)} (e : restrict A T π r S t = some (u,L)) : L.length ≤ d^2 := by
  unfold restrict at e
  generalize h : (back A π S).pull (normalized A T π r S t) = q at e
  match q with
  | none => contradiction
  | some (a,R) =>
    obtain ⟨b,U,z,len⟩ := Sims.embedded_length π (first A) h
    have eq : R = L := (Prod.mk.inj (Option.some.inj e)).2
    rw [←eq,len]
    exact short _ _ _ _ v z

end QIso.MatrixMeet

