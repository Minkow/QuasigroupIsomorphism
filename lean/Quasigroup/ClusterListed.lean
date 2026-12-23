import Quasigroup.ClusterBatch

/-! A clean batch covers every slope by an explicitly computed homomorphism of the required image distance. -/
set_option autoImplicit false
namespace QIso.Cluster
open Finset
universe u v w t s i j
attribute [local instance] QIso.Interpolate.homEq
variable {X : Type u} [AddCommGroup X] [Fintype X] {Y : Type v} [AddCommGroup Y] [DecidableEq Y]
  {A F : Finset (X →+ Y)} {R : ℕ}
open Median
variable [DecidableEq X] [Fintype Y] {xs : List X} {ys : List Y} {K p r : ℕ}
  {L : X →+ Y}
variable (t : Tight A p r R) (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys)
include t fx fy

variable (a : Clear A R xs ys (R^(4*r)))
include a

theorem central (m : F ∈ parts A R) :
    (readHom (table F xs ys (R^(4*r)))).graph = middle F :=
  decoding fx (table_spec (member m).1 (t.2 F m) fx fy)
    (ok a (by rwa [blocks_eq]))

theorem covers (u : L ∈ A) :
    ∃ B ∈ centers A R xs ys (R^(4*r)), volume (L-B) ≤ (R^(4*r))^2 := by
  obtain ⟨F,⟨m,h⟩,_⟩ := partition u R
  refine ⟨_,mem_image_of_mem _ (show F ∈ blocks A R by rwa [blocks_eq]),?_⟩
  apply rank_bound
  rw [central t fx fy a m,Median.symmetry,← pow_mul,show 2*2=4 by decide]
  exact center_near h (t.2 F m)

omit t a in
theorem list {D : X → Finset Y} {b : ℕ} {κ : ℝ}
    (hb : 0 < b) (rate : (b:ℝ)⁻¹ ≤ κ)
    (h : Tight (Interpolate.slopes b xs D) p r R)
    (c : Clear (Interpolate.slopes b xs D) R xs ys (R^(4*r))) :
    Sparse.Listed D (centers (Interpolate.slopes b xs D) R xs ys (R^(4*r)))
      κ (((R^(4*r))^2:ℕ) : ℝ) := by
  apply Interpolate.centers hb fx rate
  intro f m
  obtain ⟨B,g,q⟩ := covers h fx fy c m
  exact ⟨B,g,(as_real _ _).le.trans (Nat.cast_le.mpr q)⟩

end QIso.Cluster

