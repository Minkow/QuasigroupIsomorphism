import Quasigroup.NameRoundsSolve

/-! Each returned parameter generator determines one generator on the stable names. Conversely every profile automorphism occurs, by composing with the returned representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000
variable [Add V] [Add W] {d : A.Names ≃ B.Names} {g : V ≃+ W}

namespace Hit
variable (u : Hit A B g n)

theorem cancel (x : AddAut V) :
    (cross g (u.r.r*x)).trans u.g.symm = x := by
  ext a
  change u.r.r.symm (g.symm (g (u.r.r (x a)))) = x a
  rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]

def entry (x : groupOf u.r.S) : A.movers :=
  ⟨((u.way.map _ (u.r.ok x)).trans u.d.symm,x.val),by
    have m := (u.sound _ (u.r.ok x)).trans u.match_root.symm
    have p : (cross g (u.r.atKey x)).trans u.g.symm = x.val := u.cancel x.val
    rw [p] at m
    exact m⟩

theorem entry_at (x : groupOf u.r.S) : A.linear (u.entry x) = x.val := rfl

def decode : groupOf u.r.S →* A.movers where
  toFun := u.entry
  map_one' := A.injective (by rw [entry_at,map_one]; rfl)
  map_mul' x y := A.injective (by rw [map_mul,entry_at,entry_at,entry_at]; rfl)

theorem onto : Function.Surjective u.decode := by
  intro x
  have m : Match A A x.val.1 (A.linear x) := x.property
  have h := u.full (u.r.r * A.linear x) ⟨_,m.trans u.match_root⟩
  have p : A.linear x ∈ groupOf u.r.S := by
    change u.r.r⁻¹*(u.r.r*A.linear x) ∈ groupOf u.r.S at h
    rwa [inv_mul_cancel_left] at h
  exact ⟨⟨_,p⟩,A.injective rfl⟩

def keys := (Short.internal u.r.S).map u.decode

theorem generated : groupOf u.keys = ⊤ := by
  rw [keys,Sims.project,Short.internal_all]
  exact Subgroup.map_top_of_surjective _ u.onto

theorem length : u.keys.length ≤ 6*Clifford.costLog n^2 := by
  simpa only [keys,Short.internal,List.length_map,List.length_attach] using u.short
end Hit

end QIso.NameRounds

