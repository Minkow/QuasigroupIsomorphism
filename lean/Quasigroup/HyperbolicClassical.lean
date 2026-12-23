import Quasigroup.HyperbolicSmallIndex

/-! The intrinsic group of all linear isometries, with the quadratic refinement for skew shape. Its derived subgroup will be identified without a classification theorem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

def full (s : Shape K) (I : Type v) [Fintype I] : Subgroup (Aut I K) where
  carrier := {g | Safe s g}
  one_mem' := Safe.one
  mul_mem' := fun a b => Safe.mul a b
  inv_mem' := fun h => Safe.inv h

theorem basic (s : Shape K) (I : Type v) [Fintype I] :
    elementaryGroup s I ≤ full s I := fun _ h => safe h

theorem Safe.normalize (e : Safe s g) (b : h ∈ elementaryGroup s I) :
    g*h*g⁻¹ ∈ elementaryGroup s I :=
  conjugate e (fun _ _ => by simp [Free]) b

theorem Flat.basic (f : Flat s u v) : f.aut ∈ elementaryGroup s I :=
  f.mem (by simp [Free]) (by simp [Free])

theorem root_commutator (f : Flat s u v) (size : 4 < Fintype.card I) :
    f.aut ∈ ⁅elementaryGroup s I,elementaryGroup s I⁆ := by
  obtain ⟨a,b,t,p,q⟩ := fresh s [u,v] (by simpa using size)
  have r : Flat s a u := ⟨t.fst,f.fst,p u (by simp)⟩
  have l : Flat s b v := ⟨t.snd,f.snd,q v (by simp)⟩
  have h : r.aut b = b+u := by
    rw [r.eval,move,t.unit,map_one,q u (by simp),neg_zero,one_smul,zero_smul,add_zero]
  have d := r.fix (p v (by simp)) f.perp
  have w : Flat s (b+u) v := by
    have j := r.safe.flat l
    rwa [h,d] at j
  have m : (r.safe.flat l).aut = w.aut := by
    apply LinearEquiv.ext
    intro z
    rw [(r.safe.flat l).eval,w.eval,h,d]
  have z := Subgroup.commutator_mem_commutator r.basic l.basic
  have k : Flat s (u+b) v := by rw [add_comm]; exact w
  have y : w.aut = k.aut := by
    apply LinearEquiv.ext
    intro z
    rw [w.eval,k.eval,add_comm b u]
  rw [commutatorElement_def,r.safe.transport,m,y,←first_sum f l (symm (q u (by simp))) k,
    mul_inv_cancel_right] at z
  exact z

theorem perfect (s : Shape K) (size : 4 < Fintype.card I) :
    ⁅elementaryGroup s I,elementaryGroup s I⁆ = elementaryGroup s I := by
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro g a h b
    rw [commutatorElement_def]
    exact (elementaryGroup s I).mul_mem ((safe a).normalize b) ((elementaryGroup s I).inv_mem b)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨_,_,_,_,f,rfl⟩
  exact root_commutator f size

end QIso.Hyperbolic

