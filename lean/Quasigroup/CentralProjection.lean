import Quasigroup.AnnihilatorQuotient

/-! Each surviving idempotent singles out exactly one of the simple
components in any product presentation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open MatrixCenter
universe u v w t
variable {A : Type u} [Ring A]

open Congruence.Filtration
variable (F : Type v) [Field F] [Algebra F A]

variable [Finite F] [Finite A]

abbrev Parts (F A : Type*) [Field F] [Finite F] [Ring A] [Finite A] [Algebra F A] :=
  ↥(survivors F ↥(Subalgebra.center F A))

abbrev algebraAt (e : Parts F A) := RingAt (annihilator F e.val)
abbrev project (e : Parts F A) := cut (annihilator F e.val)

def joint : A →+* (∀ e : Parts F A, algebraAt F e) :=
  Pi.ringHom (project F)

instance finitePart (e : Parts F A) : Finite (algebraAt F e) :=
  Finite.of_surjective _ (onto (annihilator F e.val))

namespace Shape
variable (D : Shape A)

def matchPart : Parts F A ≃ Fin D.n := index F (D.points F) (D.faithful F) (D.spots F)

theorem on (e : Parts F A) : D.entry (D.matchPart F e) e.val.val = 1 := by
  rw [D.read_scalar F,show D.points F (D.matchPart F e) e.val = 1 from
    hit F (D.points F) (D.faithful F) (D.spots F) e,map_one]

theorem off (e : Parts F A) {i : Fin D.n} (ne : i ≠ D.matchPart F e) :
    D.entry i e.val.val = 0 := by
  rw [D.read_scalar F,misses F (D.points F) (D.faithful F) (D.spots F) e ne,map_zero]

theorem kernel (e : Parts F A) (x : A) :
    x ∈ annihilator F e.val ↔ D.entry (D.matchPart F e) x = 0 := by
  rw [vanishes]
  constructor
  · intro z
    have t := congrArg (D.entry (D.matchPart F e)) z
    rw [map_mul,D.on F e,one_mul,map_zero] at t
    exact t
  intro z
  apply D.zero
  intro i
  rw [map_mul]
  by_cases t : i = D.matchPart F e
  · rw [t,z,mul_zero]
  rw [D.off F e t,zero_mul]

def equiv (e : Parts F A) : algebraAt F e ≃+* D.block (D.matchPart F e) :=
  identify _ _ (D.kernel F e) (D.surj _)

include D in
theorem simple (e : Parts F A) : Simple (algebraAt F e) :=
  ⟨D.K _,inferInstance,D.d _,NeZero.pos _,⟨D.equiv F e⟩⟩

end Shape
end QIso.CentralSplit
