import Quasigroup.FibreArchivePath
import Quasigroup.FibreReadOrigin

/-! Pull back the original batch action along the stored lifts. The section need not multiply. Its old projection is a homomorphism by injectivity into the original model. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSlot
open Glue Glue.Active Glue.Family Equiv FibreArchive
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 18500

variable {β δ : Type u} {Q : Table β} {w : Follow.Ink δ}
    {u : α → δ} {v : β → δ} {e : α ≃ β}
    (U : FibreRead.Origin D Q w u v e n k) (q : FibreArchive.Path D C n k)

def old (q : FibreArchive.Path D C n k) (g : C.H) := D.proj (q.p.B.incl (q.p.B.up g))

theorem factor (g : C.H) : D.σ (old q g) = C.σ (C.proj g) := by
  rw [old,← q.p.base,q.p.B.right]

def original : C.H →* D.G where
  toFun := old q
  map_one' := U.inj (by rw [factor,map_one,map_one,map_one])
  map_mul' _ _ := U.inj (by simp only [map_mul,factor])

theorem through (g : C.H) : D.σ (original U q g) = C.σ (C.proj g) := factor q g

def names : C.H →* Perm V.Names := U.W.names.ρ.comp (original U q)

theorem stops {g : C.H} (h : C.σ (C.proj g) = 1) : names U q g = 1 := by
  have a : original U q g = 1 := U.inj (by rw [through,h,map_one])
  rw [names,MonoidHom.comp_apply,a,map_one]

theorem known (g : D.H) (i : V.Names) :
    Match D.D g i ((U.W.names.ρ (D.proj g)).symm i) := by
  intro t
  rw [U.W.at_one,U.W.at_one,D.D.conjugate,map_mul,map_mul,map_inv]
  have moved (x : α) : V.label (U.W.perm g x) = i ↔
      V.label x = (U.W.names.ρ (D.proj g)).symm i := by
    rw [U.W.transport]
    exact (U.W.names.ρ (D.proj g)).apply_eq_iff_eq_symm_apply
  have shift (x : α) :
      (U.W.perm g * U.W.perm (D.D.shift t) * (U.W.perm g)⁻¹) (U.W.perm g x) = U.W.perm g x ↔
        U.W.perm (D.D.shift t) x = x := by
    rw [Perm.mul_apply,Perm.inv_apply_self,Perm.mul_apply,(U.W.perm g).injective.eq_iff]
  constructor
  · exact fun p x hx => (shift x).mp (p _ ((moved x).mpr hx))
  intro p y hy
  obtain ⟨x,rfl⟩ := (U.W.perm g).surjective y
  exact (shift x).mpr (p _ ((moved x).mp hy))

theorem follows (g : C.H) (i : V.Names) : Match C.D g i ((names U q g).symm i) := by
  have h := q.slots (q.p.B.up g) i _ (known U _ _)
  rw [q.p.B.right] at h
  exact h

end QIso.FibreSlot

