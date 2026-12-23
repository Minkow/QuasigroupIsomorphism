import Supplement.FrameAlgebra

/-!
# The center is exactly the chosen scalar field

Conjugation by the whole primitive group preserves the center of
the algebra of any normal subgroup of the linear kernel. Maximality
can therefore be applied before a matrix model has been identified.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {P : Subgroup (AddAut V)} (A : Frame P K) (N : Subgroup P) (n : N.Normal)

def movedElement (n : N.Normal) (g : P) (f : A.space N) : A.space N :=
  ⟨_,A.move_space g (fun x hx => n.conj_mem x hx g) f.property⟩

include n in
theorem central_move (g : P) (a : A.space N)
    (z : a ∈ Subring.center (A.space N)) :
    A.movedElement N n g a ∈ Subring.center (A.space N) := by
  apply Subring.mem_center_iff.mpr
  intro b
  have e : A.movedElement N n g⁻¹ b * a = a * A.movedElement N n g⁻¹ b :=
    Subring.mem_center_iff.mp z _
  have t : A.move g ((A.move g⁻¹ b.val)*a.val) =
      A.move g (a.val*(A.move g⁻¹ b.val)) :=
    congrArg (fun x : A.space N => A.move g x.val) e
  rw [map_mul,map_mul,A.move_back] at t
  exact Subtype.ext t

def centralRing : Subring (Ops V) :=
  (Subring.center (A.space N)).map (Module.toAddMonoidEnd (A.space N) V)

include n in
theorem center_norm : Normalized P (A.centralRing N) := by
  intro g a h
  obtain ⟨x,z,rfl⟩ := h
  exact ⟨_,A.central_move N n g x z,rfl⟩

theorem center_comm : Commutative (A.centralRing N) := by
  rintro _ ⟨x,_,rfl⟩ _ ⟨y,z,rfl⟩
  exact congrArg (Module.toAddMonoidEnd (A.space N) V) (Subring.mem_center_iff.mp z x)

theorem center_ge : (Module.toAddMonoidEnd K V).range ≤ A.centralRing N := by
  rintro _ ⟨c,rfl⟩
  exact ⟨algebraMap K (A.space N) c,Subring.mem_center_iff.mpr
    (fun f => (Algebra.commutes c f).symm),rfl⟩

include n in
theorem central : Central K (A.space N) := by
  intro a h
  have sub := A.maximal.maximal _ (A.center_norm N n) (A.center_comm N) (A.center_ge N)
  obtain ⟨c,e⟩ := sub (show Module.toAddMonoidEnd (A.space N) V a ∈ A.centralRing N from
    ⟨a,Subring.mem_center_iff.mpr h,rfl⟩)
  exact ⟨c,Subtype.ext (LinearMap.ext fun x => DFunLike.congr_fun e x)⟩

end QIso.Supplement.Matrix.Frame
