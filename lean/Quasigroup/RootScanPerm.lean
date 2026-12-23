import Quasigroup.RootScanSymmetric

/-! Certify a proposed move and inverse by checking both compositions on the entire vector table. The fallback makes the implementation total on invalid input. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic Hyperbolic PlaneScan
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Y) {n : ℕ}
    (C : Polar.Chart O n)
    (nz : c ≠ 0) (t : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y)))

def checkPerm {A : Type v} (L : Deck A) (f b : A → A) : Equiv.Perm A :=
  letI := L.dec
  letI := L.present
  let p := L.cache (Y := fun _ => A) f
  let q := L.cache (Y := fun _ => A) b
  if h : ∀ z, q.get (p.get z) = z ∧ p.get (q.get z) = z then
    ⟨p.get,q.get,fun z => (h z).1,fun z => (h z).2⟩
  else 1

theorem checked {A : Type v} (L : Deck A) (f b : A → A) (r : Equiv.Perm A)
    (a : ∀ x, f x = r x) (d : ∀ x, b x = r⁻¹ x) : checkPerm L f b = r := by
  rw [checkPerm]
  split
  · exact Equiv.ext fun x => by
      change (L.cache (Y := fun _ => A) f).get x = _
      rw [Deck.cache_eq,a]
  · rename_i h
    exact False.elim (h (fun z => by simp only [Deck.cache_eq,a,d,Equiv.Perm.inv_apply_self,
      Equiv.Perm.apply_inv_self,and_self]))

def lift : (Y ≃ₗ[K] Y) →* Equiv.Perm D.V where
  toFun a := (M.e.toEquiv.trans a.toEquiv).trans M.e.symm.toEquiv
  map_one' := Equiv.ext fun x => M.e.symm_apply_apply x
  map_mul' a b := Equiv.ext fun x => by
    change M.e.symm (a (b (M.e x))) = M.e.symm (a (M.e (M.e.symm (b (M.e x)))))
    rw [M.e.apply_symm_apply]

theorem under (a : Y ≃ₗ[K] Y) (x : D.V) : M.e (lift D M a x) = a (M.e x) :=
  M.e.apply_symm_apply _

theorem faithful : Function.Injective (lift D M) := by
  intro f g h
  apply LinearEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := M.e.surjective y
  rw [←under D M,h,under D M]

end QIso.RootScan

