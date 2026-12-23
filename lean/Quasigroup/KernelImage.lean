import Quasigroup.AbelianKernels
import Quasigroup.FieldOrDivisor

/-! Use the faithful image of the ring on the current kernel.
A nonzero nonunit there gives a strict nontrivial refinement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {D : Subring (End M)} {U V : AddSubgroup M} {f : End M}

variable (comm : Commutative D) (cl : Closed D U) (pos : U ≠ ⊥) (proper : U ≠ ⊤)
    {p : ℕ} [Fact p.Prime]

def project : D →+* End U where
  toFun x := (x.val.restrict U).codRestrict U
    (fun v => cl.preserves (comm _ x.property) v.property)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev image := (project comm cl).range

def commImage : CommRing (image comm cl) where
  __ := inferInstanceAs (Ring (image comm cl))
  mul_comm x y := by
    obtain ⟨a,t⟩ := x.property
    obtain ⟨b,w⟩ := y.property
    apply Subtype.ext
    change x.val*y.val = y.val*x.val
    have k : a*b = b*a := Subtype.ext (comm _ b.property _ a.property).eq
    rw [←t,←w,←map_mul,k,map_mul]

include pos in
theorem image_live : Nontrivial (image comm cl) := by
  haveI := U.nontrivial_iff_ne_bot.mpr pos
  obtain ⟨x,h⟩ := exists_ne (0 : U)
  exact ⟨1,0,fun e => h (congrArg (fun r : image comm cl => r.val x) e)⟩

include pos in
theorem exponent (k : ∀ x : M, p • x = 0) : CharP (image comm cl) p := by
  letI := image_live comm cl pos
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  apply Subtype.ext
  rw [Subring.coe_natCast,Subring.coe_zero]
  exact AddMonoidHom.ext fun x => by
    rw [AddMonoid.End.natCast_apply]
    exact Subtype.ext (k x.val)

inductive Check (D : Subring (End M)) (U : AddSubgroup M) where
  | done : Atom D U → Check D U
  | shrink (f : End M) (m : f ∈ D) (ne : U ⊓ f.ker ≠ ⊥) (lt : U ⊓ f.ker < U) : Check D U

def fromBad [Finite M] (x : image comm cl) (n : x ≠ 0) (bad : ¬IsUnit x) :
    Check D U := by
  let y := x.property.choose
  have e : project comm cl y = x.val := x.property.choose_spec
  refine .shrink y.val y.property ?_ ?_
  · intro trivial
    apply bad
    rw [IsUnit.isUnit_iff_mulLeft_bijective]
    letI : Finite (End U) :=
      Finite.of_injective (fun f : End U => ⇑f) DFunLike.coe_injective
    apply Finite.injective_iff_bijective.mp
    intro r s eq
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro t
    have b : x.val (r.val t) = x.val (s.val t) :=
      congrArg (fun z : image comm cl => z.val t) eq
    have a : x.val (r.val t - s.val t) = 0 := by rw [map_sub,b,sub_self]
    rw [←e] at a
    apply sub_eq_zero.mp
    apply Subtype.ext
    exact AddSubgroup.mem_bot.mp (trivial ▸
      (show (r.val t - s.val t).val ∈ U ⊓ y.val.ker from
        ⟨(r.val t - s.val t).property,congrArg Subtype.val a⟩))
  · refine lt_of_le_of_ne inf_le_left ?_
    intro eq
    apply n
    apply Subtype.ext
    rw [←e]
    apply AddMonoidHom.ext
    intro v
    exact Subtype.ext (show v.val ∈ U ⊓ y.val.ker by rw [eq]; exact v.property).2

end QIso.Soluble.Linear
