import Quasigroup.CyclicFieldMinimum

/-! A proof-only reference model. Its group action is K-linear and its additive commutant is exactly the scalar field. Transport in either direction uses an additive equivalence alone. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

variable {K : Type w} [Field K] {Y : Type v} [AddCommGroup Y] [Module K Y]

structure Chart (G : Type u) (X Y : Type v) (K : Type w) [Group G]
    [AddCommGroup X] [DistribMulAction G X] [Field K] [AddCommGroup Y] [Module K Y] where
  e : X ≃+ Y
  ρ : G →* AddAut Y
  maps : ∀ g z, e (g • z) = ρ g (e z)
  over : ∀ g (c : K) z, ρ g (c • z) = c • ρ g z
  full : ∀ f : Y →+ Y, (∀ g z, f (ρ g z) = ρ g (f z)) →
    ∃ c : K, ∀ z, f z = c • z

namespace Chart
variable (B : Chart G X Y K)

def scalar (c : K) : X →+ X :=
  AddMonoidHom.mk' (fun z => B.e.symm (c • B.e z))
    (fun x y => by simp only [map_add,smul_add])

omit [DecidableEq X] [Fintype X] in
theorem apply (c : K) (z : X) : B.e (B.scalar c z) = c • B.e z :=
  B.e.apply_symm_apply _

omit [DecidableEq X] [Fintype X] in
theorem law (c : K) (g : G) (z : X) :
    B.scalar c (g • z) = g • B.scalar c z := by
  apply B.e.injective
  rw [B.apply,B.maps,B.maps,B.apply,B.over]

omit [DecidableEq X] [Fintype X] in
theorem onto (f : X →+ X) (h : ∀ (g : G) z, f (g • z) = g • f z) :
    ∃ c, f = B.scalar c := by
  let u := B.e.toAddMonoidHom.comp (f.comp B.e.symm.toAddMonoidHom)
  have v (z : X) : u (B.e z) = B.e (f z) := by
    change B.e (f (B.e.symm _)) = _
    rw [B.e.symm_apply_apply]
  have k (g : G) (z : Y) : u (B.ρ g z) = B.ρ g (u z) := by
    obtain ⟨z,rfl⟩ := B.e.surjective z
    rw [←B.maps,v,h,B.maps,v]
  obtain ⟨c,t⟩ := B.full u k
  exact ⟨c,AddMonoidHom.ext fun z => B.e.injective
    ((v z).symm.trans ((t (B.e z)).trans (B.apply c z).symm))⟩

end Chart
end QIso.CyclicField

