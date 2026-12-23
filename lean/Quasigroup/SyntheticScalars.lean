import Quasigroup.SyntheticDirections
import Mathlib.RingTheory.IntegralDomain

/-! Form the scalar ring inside the additive endomorphisms, and prove that a scalar killing a nonzero vector vanishes everywhere. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Vec
variable {U V W : Vec h}

def scalars (h : Horizon P) : Subring (AddMonoid.End (Vec h)) where
  carrier := {f | ∀ ⦃p : Dir h⦄ ⦃U : Vec h⦄, Parallel p U → Parallel p (f U)}
  zero_mem' := fun _ _ _ => Parallel.zero _
  one_mem' := fun _ _ e => e
  add_mem' := fun {_ _} f g _ _ e => Parallel.add (f e) (g e)
  neg_mem' := fun {_} f _ _ e => Parallel.neg (f e)
  mul_mem' := fun {_ _} f g _ _ e => f (g e)

abbrev K (h : Horizon P) := ↥(scalars h)

variable {A B : K h}

theorem kill_other (n : p ≠ q) (u : Parallel p U) (e : U ≠ 0)
    (z : A.val U = 0) (v : Parallel q V) : A.val V = 0 := by
  by_contra m
  obtain ⟨r,t⟩ := some_dir (U+V)
  have y := A.property t
  rw [map_add,z,zero_add] at y
  have d := y.unique (A.property v) m
  subst r
  have c := t.sub v
  rw [add_sub_cancel_right] at c
  exact n (u.unique c e)

theorem kill (e : U ≠ 0) (z : A.val U = 0) : A = 0 := by
  obtain ⟨p,u⟩ := some_dir U
  obtain ⟨q,W,n,w,k⟩ := transversal p
  have b := kill_other n u e z w
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro V
  obtain ⟨r,v⟩ := some_dir V
  by_cases t : p = r
  · subst r
    exact kill_other n.symm w k b v
  exact kill_other t u e z v

instance finiteScalars (h : Horizon P) : Finite (K h) :=
  Finite.of_injective (fun A : K h => fun V => A.val V)
    (fun _ _ z => Subtype.ext (AddMonoidHom.ext (congrFun z)))

instance no_zero (h : Horizon P) : NoZeroDivisors (K h) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro A B e
    by_cases b : A = 0
    · exact Or.inl b
    right
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro U
    change B.val U = 0
    by_contra m
    exact b (kill m (congrArg (fun L : K h => L.val U) e))

end Vec

end QIso.Geometry.Synthetic

