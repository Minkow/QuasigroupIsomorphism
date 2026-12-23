import Quasigroup.SignedIndexResidual

/-! Fixing a set of omitted hyperbolic pairs costs two vector images
per pair. The quotient after that step is bounded using the residual pair. -/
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

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

open Subgroup
variable {T : Type*} [Finite T] [Finite K]

theorem omitted (F : Component s I G)
    (h : ∀ g ∈ H, OutsideFixed K C g) (labels : T → I)
    (cover : ∀ i ∈ C, i ∉ J → ∃ a, labels a = i) :
    (H ⊓ walls G K J).relIndex H ≤ (Nat.card (V I K)^2)^(Nat.card T) := by
  let code : H → T → V I K × V I K := fun a t => values K I a.val (labels t)
  suffices b : (H ⊓ walls G K J).relIndex H ≤ Nat.card (T → V I K × V I K) by
    simpa only [Nat.card_fun,Nat.card_prod,pow_two] using b
  refine left_index _ _ code ?_
  intro a b eq
  refine ⟨H.mul_mem (H.inv_mem a.property) b.property,?_⟩
  intro d i m x
  apply (F.iso _).fixes
  rw [mul_smul,inv_smul_eq_iff]
  by_cases y : i ∈ C
  · obtain ⟨t,rfl⟩ := cover i y m
    exact (col_of_values (congrFun eq t) d).symm
  exact (h b.val b.property d _ y 1).trans (h a.val a.property d _ y 1).symm

theorem HasRoots.subindex (h : HasRoots F form J) (jJ : j ∈ J)
    (sub : H ≤ F.D) (incl : F.region form J ≤ H)
    (st : ∀ g ∈ H, State s form C g) (labels : T → I)
    (cover : ∀ i ∈ C, i ∉ J → ∃ a, labels a = i) :
    (F.region form J).relIndex H ≤ (Nat.card (V I K)^2)^(Nat.card T+1) := by
  let B := H ⊓ walls G K J
  have a : F.region form J ≤ B := le_inf incl F.fixed_outside
  have b : B ≤ H := inf_le_left
  have k := h.residual jJ (b.trans sub) (fun g m => ⟨(st g (b m)).regular,m.2⟩)
  have n := omitted F (fun g m => (st g m).out) labels cover
  rw [←relIndex_mul_relIndex _ _ _ a b,pow_succ,mul_comm]
  exact Nat.mul_le_mul n k

theorem HasRoots.region_index (h : HasRoots F form C) (inc : J ⊆ C)
    (jJ : j ∈ J) (labels : T → I) (cover : ∀ i ∈ C, i ∉ J → ∃ a, labels a = i) :
    (F.region form J).relIndex (F.region form C) ≤ (Nat.card (V I K)^2)^(Nat.card T+1) :=
  (h.restrict inc).subindex jJ (F.sub _ _) (F.restrict inc)
    (fun _ m => ⟨F.regular m,F.outside m⟩) labels cover


end QIso.Signed
