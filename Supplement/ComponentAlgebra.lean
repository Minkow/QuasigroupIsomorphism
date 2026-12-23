import Supplement.ComponentLifts

/-!
# Central simplicity of the algebra of an individual component

Only the algebra of the entire normal preimage is known a priori to
be central simple. The commuting factor lemma passes these properties
to each component without supposing that it is itself normal.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Socle Diagonal Index
universe v
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} (A : Frame P K) {f : P →* F} {S : Subgroup F}

def unitsIn (T : Subalgebra K (End K V)) : Subgroup P where
  carrier := {x | ∃ h : x ∈ A.H, A.matrix x h ∈ T ∧ A.matrix x⁻¹ (A.H.inv_mem h) ∈ T}
  one_mem' := ⟨A.H.one_mem,T.one_mem,T.one_mem⟩
  mul_mem' := by
    rintro x y ⟨h,m,t⟩ ⟨k,p,q⟩
    refine ⟨A.H.mul_mem h k,T.mul_mem m p,?_⟩
    exact T.mul_mem q t
  inv_mem' := by
    rintro x ⟨h,m,t⟩
    refine ⟨A.H.inv_mem h,t,?_⟩
    exact m

theorem pieces_generate (a : Atom S) (onto : Function.Surjective f)
    (sub : S.comap f ≤ A.H) (i : Component S) {T : Subalgebra K (End K V)}
    (h : ∀ j : Component S, A.space (piece f j) ≤ T) : A.space (S.comap f) ≤ T := by
  have le : S.comap f ≤ A.unitsIn T := by
    apply generate a onto i
    intro j x hx
    have m := sub (piece_le f j hx)
    exact ⟨m,h j (A.belongs m hx),
      h j (A.belongs (A.H.inv_mem m) ((piece f j).inv_mem hx))⟩
  apply Algebra.adjoin_le
  rintro _ ⟨x,hx,k,rfl⟩
  obtain ⟨_,t,_⟩ := le hx
  exact t

namespace Projection
variable {A} (B : Projection A f)
include B

theorem piece_factor [Nontrivial V] (a : Atom S) (na : Nonabelian S)
    (sub : S.comap f ≤ A.H) (i : Component S) :
    Factor (A.space (piece f i)) (A.space (S.comap f)) := by
  refine ⟨A.monotone (piece_le f i),A.pieces_generate a B.onto sub i ?_⟩
  intro j x hx
  apply Algebra.subset_adjoin
  by_cases h : i = j
  · subst j
    exact Or.inl hx
  exact Or.inr (show Commutes (A.space (piece f i)) x from fun y hy =>
    A.commute (S := piece f i) (T := piece f j) (B.piece_commutes a na sub h) y hy x hx)

end Projection
end QIso.Supplement.Matrix.Frame
