import Quasigroup.FibreReadSolve

/-! Prescribe an image by a two-color comparison. Once it succeeds the subgroup of the returned coset fixes the source, regardless of the representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
variable {T : Type u} (ρ : G →* Perm T) (x y : T)
    (A : Access G n c ε) (cap : Nat.card T ≤ NameBoard.limit n ε) (g : G) (L : List G)

def flag (x y : T) : ULift.{u} Bool := ⟨decide (y = x)⟩

def motion : Motion (some (g,L)) T T where
  act h _ := ρ h
  triple := by
    rintro a b c _ _ _ _ _ rfl i j h
    change ρ c i = ρ b j at h
    simp only [map_mul,map_inv,Perm.mul_apply,h,Perm.inv_apply_self]

def select [Finite T] : NameBoard.Response
    (fun z => z ∈ coset g (groupOf L) ∧ ρ z x = y) n c ε := by
  letI := Fintype.ofFinite T
  let t := paint A (motion ρ g L) cap (flag x) (flag y)
  refine ⟨t.state,t.spent,?_,t.compact,t.paid⟩
  intro z
  refine Iff.trans ?_ (t.correct z)
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h,fun i => congrArg ULift.up (decide_eq_decide.mpr ?_)⟩
    change i = x ↔ ρ z i = y
    rw [←e,(ρ z).injective.eq_iff]
  rintro ⟨h,p⟩
  exact ⟨h,(decide_eq_decide.mp (congrArg ULift.down (p x))).mp rfl⟩

theorem fixed {r : G} {S : List G}
    (h : ∀ z, z ∈ coset r (groupOf S) → ρ z x = y) :
    ∀ z ∈ groupOf S, ρ z x = x := by
  intro z p
  have a := h (r*z) (mem_coset.mpr ⟨_,p,rfl⟩)
  rw [map_mul,Perm.mul_apply,←h r (Motion.base r S),(ρ r).injective.eq_iff] at a
  exact a

end QIso.FibreRead

