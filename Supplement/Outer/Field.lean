import Supplement.Outer.Representatives
import Supplement.HermitianCoordinates

/-!
# The field part disappears at the second derived subgroup

We compare the two composite maps on the field itself. No choice of a
preferred field automorphism for a given quotient action is required.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Outer
open Module Subgroup
universe v
variable {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V]
  {T : Subgroup (V ≃ₗ[K] V)} [Finite T] {a b : MulAut (T ⧸ center T)}

theorem field_comm (p : ℕ) [Fact p.Prime] [CharP K p] (s t : K ≃+* K) (c : K) :
    s (t c) = t (s c) := by
  letI := ZMod.algebra K p
  letI : CommGroup (K ≃ₐ[ZMod p] K) := IsCyclic.commGroup
  exact DFunLike.congr_fun (mul_comm (Hermitian.asAlg p s) (Hermitian.asAlg p t)) c

theorem linear_commutator (p : ℕ) [Fact p.Prime] [CharP K p]
    (u : Direct T.subtype a) (v : Direct T.subtype b) : By T ⊤ ⁅a,b⁆ := by
  obtain ⟨s,hs⟩ := u
  obtain ⟨t,ht⟩ := v
  have first : Implements a s.e := hs
  have second : Implements b t.e := ht
  let f := s.e.trans t.e
  let g := t.e.trans s.e
  have scale (c : K) (x : V) : f (c • x) = t.field (s.field c) • f x := by
    change t.e (s.e (c • x)) = t.field (s.field c) • t.e (s.e x)
    rw [s.scale,t.scale]
  have lin (c : K) (x : V) : (f.symm.trans g) (c • x) = c • (f.symm.trans g) x := by
    obtain ⟨c,rfl⟩ := (t.field.toEquiv.surjective.comp s.field.toEquiv.surjective) c
    obtain ⟨x,rfl⟩ := f.surjective x
    change g (f.symm (t.field (s.field c) • f x)) =
      t.field (s.field c) • g (f.symm (f x))
    rw [←scale,f.symm_apply_apply,f.symm_apply_apply]
    change s.e (t.e (c • x)) = t.field (s.field c) • s.e (t.e x)
    rw [t.scale,s.scale,field_comm p]
  let r : V ≃ₗ[K] V := { f.symm.trans g with map_smul' := lin }
  rw [ratio]
  exact ⟨r,mem_top _,(first.mul second).mul (second.mul first).inv⟩

theorem linear_series [FiniteDimensional K V] (p : ℕ) [Fact p.Prime] [CharP K p]
    (all : ∀ a, Realizes T.subtype a) :
    ∀ a ∈ derivedSeries (MulAut (T ⧸ center T)) 2, By T ⊤ a :=
  step (n := 1) (by_closed T ⊤) (direct_series all) (fun _ _ => linear_commutator p)

end QIso.Supplement.Outer
