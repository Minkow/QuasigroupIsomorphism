import Supplement.Coordinates

/-!
# Matching hyperbolic pairs over two finite fields

The multiplier is kept in the second coordinate. This convention also
works for a quadratic plane, whose value on a pair is the product of
its coordinates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Sesqui Module Polar
universe u v
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {L W : Type v} [Field L] [AddCommGroup W] [Module L W]

def planeMap (τ : K ≃+* L) (c : Lˣ) : (K × K) ≃+ (L × L) where
  toFun x := (τ x.1, c.val * τ x.2)
  invFun y := (τ.symm y.1, τ.symm (c.inv * y.2))
  left_inv := by
    intro x
    simp only [τ.symm_apply_apply,← mul_assoc,c.inv_val,one_mul]
  right_inv := by
    intro y
    simp only [τ.apply_symm_apply,← mul_assoc,c.val_inv,one_mul]
  map_add' := by intro a b; simp [mul_add]

variable {O : Model K V} {D : Model L W}

def joinPlanes (P : Pair O) (R : Pair D) (c : Lˣ)
    (F : Coordinates K P.part.rest L R.part.rest) : Coordinates K V L W where
  field := F.field
  e := (P.part.split.symm.toAddEquiv.trans
    ((planeMap F.field c).prodCongr F.e)).trans R.part.split.toAddEquiv
  scale k x := by
    obtain ⟨⟨a,u⟩,rfl⟩ := P.part.split.surjective x
    change R.part.split ((planeMap F.field c).prodCongr F.e
      (P.part.split.symm (k • P.part.split (a,u)))) =
      F.field k • R.part.split ((planeMap F.field c).prodCongr F.e
        (P.part.split.symm (P.part.split (a,u))))
    rw [map_smul,P.part.split.symm_apply_apply,←map_smul]
    apply congrArg R.part.split
    apply Prod.ext
    · change planeMap F.field c (k • a) = F.field k • planeMap F.field c a
      apply Prod.ext
      · exact map_mul F.field _ _
      change c.val * F.field (k * a.2) = F.field k * (c.val * F.field a.2)
      rw [map_mul,mul_left_comm]
    exact F.scale k u

theorem join_value (P : Pair O) (R : Pair D) (c : Lˣ)
    (F : Coordinates K P.part.rest L R.part.rest) (a : K × K) (x : P.part.rest) :
    (joinPlanes P R c F).e (P.part.split (a,x)) =
      R.part.split (planeMap F.field c a,F.e x) := by
  change R.part.split ((planeMap F.field c).prodCongr F.e
    (P.part.split.symm (P.part.split (a,x)))) = _
  rw [P.part.split.symm_apply_apply]
  rfl

theorem join_quadratic (P : Pair O) (R : Pair D) (c : Lˣ)
    (F : Coordinates K P.part.rest L R.part.rest)
    (m : O.marked = true) (n : D.marked = true)
    (rest : ∀ u, R.residual.q (F.e u) = c.val * F.field (P.residual.q u)) (x : V) :
    D.q ((joinPlanes P R c F).e x) = c.val * F.field (O.q x) := by
  obtain ⟨⟨a,u⟩,rfl⟩ := P.part.split.surjective x
  rw [join_value,R.split_q n,P.split_q m,rest,map_add,map_mul]
  change F.field a.1 * (c.val * F.field a.2) + _ = _
  ring

namespace Alternating

/-- A uniform normalized model, including characteristic two. -/
def model (B : Form K V) (_id : ∀ c, B.σ c = c) (alt : B.Alternating) : Model K V where
  s := ⟨RingEquiv.refl K,fun _ => rfl,1,by simp⟩
  B := {
    σ := RingEquiv.refl K
    ε := -1
    val := B.val
    add := B.add
    scale := B.scale
    swap := fun x y => by rw [B.skew alt,neg_one_mul]; rfl
    reg := B.reg }
  q := 0
  marked := false
  twist := rfl
  sign := rfl
  plain := fun _ => ⟨rfl,fun x => ⟨0,by
    change B x x + (0 : K) - _ = 0
    rw [alt x,map_zero]; simp⟩⟩
  extra := fun e => by contradiction

theorem exists_pair [Nontrivial V] (B : Form K V) (id : ∀ c, B.σ c = c)
    (alt : B.Alternating) : Nonempty (Pair (model B id alt)) := by
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  obtain ⟨y,hy⟩ := (model B id alt).unit hx
  exact ⟨⟨x,y,alt x,alt y,hy,rfl,rfl⟩⟩

theorem coordinates [Finite V] [Finite W] (B : Form K V) (E : Form L W)
    (bi : ∀ c, B.σ c = c) (ei : ∀ c, E.σ c = c)
    (ba : B.Alternating) (ea : E.Alternating) (τ : K ≃+* L)
    (eq : finrank K V = finrank L W) :
    ∃ F : Coordinates K V L W, ∀ x y, E (F.e x) (F.e y) = F.field (B x y) := by
  generalize bound : finrank K V = n at *
  rw [← bound] at eq
  induction n using Nat.strong_induction_on generalizing V W with
  | h n ih =>
    letI : FiniteDimensional K V := Module.Finite.of_finite
    letI : FiniteDimensional L W := Module.Finite.of_finite
    by_cases z : finrank K V = 0
    · letI : Subsingleton V := finrank_zero_iff.mp z
      refine ⟨matchingBasis τ eq,fun x y => ?_⟩
      rw [Subsingleton.elim x 0,map_zero,B.zero_left,E.zero_left,map_zero]
    letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
    letI : Nontrivial W := finrank_pos_iff.mp (show 0 < finrank L W by omega)
    obtain ⟨P⟩ := exists_pair B bi ba
    obtain ⟨R⟩ := exists_pair E ei ea
    have r := P.rank
    have t := R.rank
    obtain ⟨F,hF⟩ := ih (finrank K P.part.rest) (by omega) P.part.reduced R.part.reduced
      (fun _ => rfl) (fun _ => rfl) (fun x => ba x.val) (fun x => ea x.val)
      rfl (by omega)
    refine ⟨joinPlanes P R 1 F,fun x y => ?_⟩
    obtain ⟨⟨a,x⟩,rfl⟩ := P.part.split.surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := P.part.split.surjective y
    rw [join_value,join_value]
    change (model E ei ea).B _ _ = F.field ((model B bi ba).B _ _)
    rw [R.part.separate,P.part.separate,hF,map_add]
    simp [Pair.plane,model,planeMap]

end Alternating
end QIso.Supplement
