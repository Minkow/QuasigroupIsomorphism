import Supplement.Recognition.Opposite

/-!
# Totally singular subspaces and cliques

The span of a clique is totally singular for the marking itself.
Counting its projective points recovers the maximal possible dimension.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {U : Submodule K V}

abbrev InSpace (U : Submodule K V) := Point K (fun x => x ∈ U)

theorem in_count [Finite V] (U : Submodule K V) :
    Nat.card (InSpace U) * (Nat.card K - 1) + 1 = Nat.card K ^ finrank K U := by
  letI : FiniteDimensional K U := Module.Finite.of_finite
  let j : {x : V // x ≠ 0 ∧ x ∈ U} ≃ {u : U // u ≠ 0} := {
    toFun x := ⟨⟨x.val,x.property.2⟩,fun e => x.property.1 (congrArg Subtype.val e)⟩
    invFun u := ⟨u.val.val,fun e => u.property (Subtype.ext e),u.val.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have e := Point.count K (fun x => x ∈ U) (fun t a => U.smul_mem a t)
  rw [Nat.card_congr j,punctured,Nat.card_units] at e
  rw [←Module.natCard_eq_pow_finrank (K := K) (V := U)]
  exact (congrArg (· + 1) e.symm).trans (Nat.sub_add_cancel Nat.card_pos)

theorem clique_span {s : Set V} (t : ∀ x ∈ s, Singular O x)
    (h : ∀ x ∈ s, ∀ y ∈ s, O.B x y = 0) : Totally O (Submodule.span K s) := by
  let L := Submodule.span K s
  have a : L ≤ perp O.B L := by
    apply Submodule.span_le.mpr
    intro x m
    have r : L ≤ LinearMap.ker (O.B.right x) :=
      Submodule.span_le.mpr (fun y n => h x m y n)
    exact fun _ k => r k
  refine ⟨fun _ m => a m,?_⟩
  intro x m
  induction m using Submodule.span_induction with
  | mem x h => exact (t x h).2
  | zero => exact q_origin O
  | add x y hx hy i j => rw [q_orth O (a hx _ hy),i,j,add_zero]
  | smul c x _ i => rw [q_scale,i,mul_zero]

def Totally.embed (t : Totally O U) (X : InSpace U) : PolarPoint O :=
  ⟨X.line,X.vec,X.nz,t.singular X.good,X.span_eq⟩

theorem Totally.embed_mem (t : Totally O U) (X : InSpace U) : (t.embed X).vec ∈ U := by
  have e : X.line ≤ U := by rw [X.span_eq]; exact (span_singleton_le_iff_mem _ _).mpr X.good
  exact e (t.embed X).mem

theorem Totally.embed_inj (t : Totally O U) : Function.Injective t.embed :=
  fun _ _ h => Point.ext (congrArg (fun z : PolarPoint O => z.line) h)

theorem Totally.adjacent (t : Totally O U) (X Y : InSpace U) : Orth (t.embed X) (t.embed Y) :=
  t.1 _ (t.embed_mem X) _ (t.embed_mem Y)

def Half (O : Model K V) := ∃ U : Submodule K V, Totally O U ∧ 2*finrank K U = finrank K V

variable {L W : Type w} [Field L] [AddCommGroup W] [Module L W] {D : Model L W}
  {f : PolarPoint O ≃ PolarPoint D}

def imageSpace (f : PolarPoint O ≃ PolarPoint D) (u : Totally O U) : Submodule L W :=
  Submodule.span L (Set.range (fun X : InSpace U => (f (u.embed X)).vec))

theorem Collineation.total (h : Collineation f) (u : Totally O U) :
    Totally D (imageSpace f u) := by
  apply clique_span
  · rintro _ ⟨X,rfl⟩
    exact (f (u.embed X)).good
  rintro _ ⟨X,rfl⟩ _ ⟨Y,rfl⟩
  exact (h _ _).mp (u.adjacent X Y)

theorem image_count [Finite W] (f : PolarPoint O ≃ PolarPoint D) (u : Totally O U) :
    Nat.card (InSpace U) ≤ Nat.card (InSpace (imageSpace f u)) := by
  have m (X : InSpace U) : (f (u.embed X)).vec ∈ imageSpace f u :=
    Submodule.subset_span ⟨X,rfl⟩
  let j (X : InSpace U) : InSpace (imageSpace f u) :=
    ⟨(f (u.embed X)).line,_,(f (u.embed X)).nz,m X,(f (u.embed X)).span_eq⟩
  exact Nat.card_le_card_of_injective j (fun _ _ e =>
    u.embed_inj (f.injective (Point.ext (congrArg (fun z : InSpace (imageSpace f u) => z.line) e))))

variable [Finite K] [Finite V] [Finite L] [Finite W] (hi : 17 ≤ finrank K V)
  (hj : 17 ≤ finrank L W) (h : Collineation f)
include hi hj h

theorem Collineation.rank (u : Totally O U) : finrank K U ≤ finrank L (imageSpace f u) := by
  have b := Nat.add_le_add_right (Nat.mul_le_mul_right (Nat.card K - 1) (image_count f u)) 1
  rw [in_count,h.field hi hj,in_count] at b
  exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp b

theorem Collineation.half : Half O → Half D := by
  rintro ⟨U,u,d⟩
  have a := h.rank hi hj u
  have b := (h.total u).small
  have t := h.dim hi hj
  exact ⟨_,h.total u,by omega⟩

end QIso.Supplement.Recognition
