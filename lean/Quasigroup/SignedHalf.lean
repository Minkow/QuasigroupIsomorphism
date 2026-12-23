import Quasigroup.SignedProfiles
import Quasigroup.DetectionSource

/-! For linear type, projection onto a single half gives the two
coordinate charts from one full chart. Both natural halves are quotients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K]
  {M : Type r} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
attribute [local instance] Tensor.diagonal
local notation "VV" => (V I K ⊗[ZMod p] V I K)

open Congruence
variable {P : Fin 6 ↪ I} {L N : Set (Side × I)}
  {R : Section G (V I K ⊗[ZMod p] V I K) M}
  {H : Subgroup G}
  {W : Type l} [AddCommGroup W] [Module (ZMod p) W]
  {ρ : H →* (Module.End (ZMod p) W)ˣ}

variable {U : Side → Set (Side × I)}

variable {J B C : Set I}

def keep (d : Side) : A I K := (place d).comp (read d)

omit [Fintype I] [DecidableEq I] in
theorem keeps (d : Side) (x : I → K) : keep d (place d x) = place d x := by
  cases d <;> rfl

omit [Fintype I] [DecidableEq I] in
theorem deletes (d : Side) (x : I → K) : keep (opp d) (place d x) = 0 := by
  cases d <;> rfl

omit [Fintype I] in
theorem selected (d : Side) (x : K) (i : I) : keep d (atom d i x) = atom d i x :=
  keeps _ _

omit [Fintype I] in
theorem selects (d : Side) (v : band K (whole C pos)) :
    keep (opp d) v.val ∈ band K (halves C d) := by
  let B := band K (halves C d)
  refine band_induction (P := fun x => keep (opp d) x ∈ B) ?_ ?_ ?_ ?_ v
  · intro e i m x
    rcases eq_or_ne e (opp d) with rfl | ne
    · rw [selected]
      exact (axis (L := halves C d) (d := opp d) (i := i) ⟨m,rfl⟩ x).property
    have h : e = d := by cases d <;> cases e <;> first | rfl | exact (ne rfl).elim
    subst e
    rw [show keep (opp d) (atom d i x) = 0 from deletes _ _]
    exact B.zero_mem
  · exact by simpa only [map_zero] using B.zero_mem
  · intro x y hx hy; rw [map_add]; exact B.add_mem hx hy
  intro x hx; rw [map_neg]; exact B.neg_mem hx

omit [Fintype I] in
theorem contains (d : Side) : band K (halves C d) ≤ band K (whole C pos) := by
  refine AddSubgroup.closure_mono ?_
  rintro x ⟨e,i,m,y,k⟩
  exact ⟨e,i,m.1,y,k⟩

omit [Fintype I] in
theorem selects_id (d : Side) (v : band K (halves C d)) : keep (opp d) v.val = v.val := by
  refine band_induction (P := fun x => keep (opp d) x = x) ?_ (map_zero _) ?_ ?_ v
  · intro e i m x
    rw [show e = opp d from m.2,selected]
  · intro x y a b; rw [map_add,a,b]
  intro x a; rw [map_neg,a]

def project (K : Type u) [Field K] (C : Set I) (d : Side) :
    band K (whole C pos) →+ band K (halves C d) :=
  AddMonoidHom.mk' (fun x => ⟨_,selects d x⟩) (fun _ _ => Subtype.ext (map_add (keep _) _ _))

omit [Fintype I] in
theorem onto_project (K : Type u) [Field K] (C : Set I) (d : Side) :
    Function.Surjective (project K C d) := fun x =>
  ⟨⟨x.val,contains d x.property⟩,Subtype.ext (selects_id d x)⟩


end QIso.Signed
