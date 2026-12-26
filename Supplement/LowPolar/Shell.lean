import Supplement.Index.Isometries
import Supplement.PolarIndex.Minimum

/-!
# Size of a nonzero norm level in the untwisted case

Scale each vector by every nonzero scalar. Equality of two images
determines the scalar up to sign. A single auxiliary bit separates
the signs, including when they coincide.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

omit [Finite V] in
theorem sign_bit (K : Type v) [Field K] [Finite K] :
    ∃ b : Kˣ → Bool, ∀ x y, b x = b y → (x : K)^2 = (y : K)^2 → x = y := by
  letI := Fintype.ofFinite Kˣ
  let e := Fintype.equivFin Kˣ
  refine ⟨fun x => decide (e x ≤ e (-x)),?_⟩
  intro x y h t
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with q|q
  · exact Units.ext q
  have s : x = -y := Units.ext q
  subst x
  apply e.injective
  rcases lt_trichotomy (e (-y)) (e y) with a|a|a
  · simp [a.le,a.not_ge] at h
  · exact a
  simp [a.le,a.not_ge] at h

theorem level {U : Submodule K V} (h : ∀ a, O.s.σ a = a) {d : K} (z : d ≠ 0)
    {A : Type*} (x : A → U) (inj : Function.Injective x)
    (q : ∀ t, O.N (x t) = d) : Nat.card K * Nat.card A ≤ 4 * Nat.card U := by
  obtain ⟨b,l⟩ := sign_bit K
  let f (p : Kˣ × A) : Bool × U := (b p.1,(p.1 : K) • x p.2)
  have i : Function.Injective f := by
    rintro ⟨u,r⟩ ⟨v,s⟩ t
    have p : b u = b v := congrArg Prod.fst t
    have a : (u : K) • x r = (v : K) • x s := congrArg Prod.snd t
    have m : O.N ((u : K) • (x r : V)) = O.N ((v : K) • (x s : V)) :=
      congrArg (fun y : U => O.N y) a
    rw [O.homogeneous,O.homogeneous,h,h,q,q,←sq,←sq] at m
    have e := l u v p (mul_right_cancel₀ z m)
    subst v
    have k := inj (smul_right_injective U u.ne_zero a)
    rw [k]
  haveI : Finite A := Finite.of_injective x inj
  have t := Nat.card_le_card_of_injective f i
  rw [Nat.card_prod,Nat.card_prod,Nat.card_units,Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at t
  have u : Nat.card K ≤ 2*(Nat.card K-1) := by have := Finite.one_lt_card (α := K); omega
  calc
    _ ≤ (2*(Nat.card K-1))*Nat.card A := Nat.mul_le_mul_right _ u
    _ ≤ 2*(2*Nat.card U) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ t
    _ = _ := by ring

def fixed (O : Model K V) (U : Submodule K V) :=
  fullGroup O ⊓ Index.fixes O.B U

omit [Finite V] [Finite K] in
theorem bottom : fixed O ⊥ = fullGroup O := by
  apply inf_eq_left.mpr
  intro g h
  exact ⟨h.1,fun v l => by rw [show v = 0 from l,map_zero]⟩

theorem save (U : Submodule K V) {v : V} (p : v ∈ perp O.B U)
    (z : O.N v ≠ 0) (h : ∀ a, O.s.σ a = a) :
    Nat.card K * Nat.card (fixed O U) ≤
      4 * Nat.card (perp O.B U) * Nat.card (fixed O (U ⊔ K ∙ v)) := by
  letI := Implementer.finiteLinear K V
  have r (g : fixed O U) : g.val v ∈ perp O.B U := by
    intro x m
    have t := g.property.1.1 v x
    rw [g.property.2.2 _ m] at t
    exact t.trans (p x m)
  let f (g : fixed O U) : perp O.B U := ⟨_,r g⟩
  have u := level h z (Subtype.val : Set.range f → perp O.B U) Subtype.val_injective (by
    rintro ⟨_,g,rfl⟩
    change O.N (g.val v) = O.N v
    unfold Model.N
    rw [g.property.1.2 v,g.property.1.1 v v])
  have t : Nat.card (fixed O U) ≤ Nat.card (Set.range f) * Nat.card (fixed O (U ⊔ K ∙ v)) := by
    apply Index.label_count _ Subtype.val Subtype.val_injective (Set.rangeFactorization f)
    intro a b k
    have d : a.val v = b.val v := congrArg (fun x : Set.range f => x.val.val) k
    have l := (fixed O U).mul_mem ((fixed O U).inv_mem b.property) a.property
    refine ⟨l.1,l.2.1,?_⟩
    intro w m
    obtain ⟨x,c,y,t,rfl⟩ := Submodule.mem_sup.mp m
    obtain ⟨s,rfl⟩ := mem_span_singleton.mp t
    apply b.val.symm_apply_eq.mpr
    change a.val (x + s • v) = b.val (x + s • v)
    rw [map_add,map_add,map_smul,map_smul,a.property.2.2 _ c,b.property.2.2 _ c,d]
  exact (Nat.mul_le_mul_left _ t).trans (by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ u)

end QIso.Supplement.LowPolar
