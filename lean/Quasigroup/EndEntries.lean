import Quasigroup.EntrySplit

/-! Additive endomorphisms of a coordinate space, written as
matrices over the possibly noncommutative ring of additive
endomorphisms of one coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N] {i j : N}


abbrev EndSpace (K N : Type*) [Field K] := AddMonoid.End (N → K)
abbrev ArrayOf (K N : Type*) [Field K] := Matrix N N (AddMonoid.End K)

def scales (K : Type u) [Field K] : K →+* AddMonoid.End K where
  __ := AddMonoid.End.mulLeft
  map_one' := DFunLike.ext _ _ (fun x => one_mul x)
  map_mul' a b := DFunLike.ext _ _ (fun x => mul_assoc a b x)

def read (f : EndSpace K N) : ArrayOf K N :=
  Matrix.of fun i j => (Pi.evalAddMonoidHom (fun _ : N => K) i).comp
    (f.comp (AddMonoidHom.single (fun _ : N => K) j))

omit [Fintype N] in
theorem read_eq (f : EndSpace K N) (i j : N) (x : K) :
    read f i j x = f (Pi.single j x) i := rfl

def assemble (X : ArrayOf K N) : EndSpace K N :=
  AddMonoidHom.mk' (fun v i => ∑ j, X i j (v j)) (by
    intro v w
    funext i
    simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])

theorem read_assemble (X : ArrayOf K N) : read (assemble X) = X := by
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro x
  change (∑ k, X i k ((Pi.single j x : N → K) k)) = _
  rw [Fintype.sum_eq_single j (fun k h => by rw [Pi.single_eq_of_ne h,map_zero]),
    Pi.single_eq_same]

theorem expand (f : (N → K) →+ K) (v : N → K) :
    (∑ j, f (Pi.single j (v j))) = f v := by rw [←map_sum,Finset.univ_sum_single]

theorem assemble_read (f : EndSpace K N) : assemble (read f) = f := by
  apply DFunLike.ext
  intro x
  funext i
  exact expand ((Pi.evalAddMonoidHom _ i).comp f) x

theorem read_mul (f g : EndSpace K N) : read (f*g) = read f * read g := by
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro x
  rw [Matrix.mul_apply]
  let e : AddMonoid.End K →+ K := AddMonoidHom.eval x
  change f (g (Pi.single j x)) i = e (∑ k, read f i k * read g k j)
  rw [map_sum]
  exact (expand ((Pi.evalAddMonoidHom _ i).comp f) (g (Pi.single j x))).symm

def coeff : EndSpace K N ≃+* ArrayOf K N where
  toFun := read
  invFun := assemble
  left_inv := assemble_read
  right_inv := read_assemble
  map_mul' := read_mul
  map_add' _ _ := rfl

theorem linear_entries (X : Matrix N N K) :
    coeff (Matrix.toLin' X).toAddMonoidHom = X.map (scales K) := by
  apply Matrix.ext
  intro i j
  apply DFunLike.ext
  intro x
  change (X *ᵥ Pi.single j x) i = X i j * x
  rw [mulVec_single]
  rfl

end QIso.Coefficient
