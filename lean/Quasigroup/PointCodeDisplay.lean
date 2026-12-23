import Quasigroup.PointCodePhysical

/-! A faithful normalized display yields an embedding that agrees with each new generator on the old support. Its inverse occurs only in this proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Factors Clifford PrimeCuts KnownBoard Short Schreier Glue
variable {n c : ℕ} {ε : ℝ} {d : Data α l}
  {H K : Subgroup (Perm α)} [Fintype α] {s s' : State (Perm α)}

open Grow Sweep
variable {A B A' B' I J : Set α} {U W : Finset α} {r : Perm α} {L : List (Perm α)}
    {P Q : Table α}

theorem Accounts.write (D : Motion s ↥U ↥W) (a : Accounts s d n c ε)
    (faith : D.Separates) (q : Literal D I J) (sub : used d ⊆ I) :
    Accounts D.write d n c ε := by
  cases s with
  | none => exact fun _ _ e => by contradiction
  | some t =>
    obtain ⟨r,L⟩ := t
    intro f R e
    have eq : (internal L).map D.display = R := (Prod.mk.inj (Option.some.inj e)).2
    have p : groupOf R = D.display.range := by
      rw [← eq,Sims.project,internal_all]
      exact MonoidHom.range_eq_map D.display |>.symm
    rw [p]
    let b := MulEquiv.ofBijective D.display.rangeRestrict
      ⟨fun _ _ h => D.display_inj faith (congrArg Subtype.val h),
       D.display.rangeRestrict_surjective⟩
    apply (a r L rfl).restrict b.symm.toMonoidHom b.symm.injective
    intro g
    have id : D.display (b.symm g) = g.val := congrArg Subtype.val (b.apply_symm_apply g)
    have v := (display q (b.symm g)).symm.mono sub
    rw [id] at v
    exact v

structure Ready (D : Run (Perm α) A B) (d : Data α l) (n c : ℕ) (ε : ℝ) : Prop where
  faithful : D.map.Separates
  accounts : Accounts D.out d n c ε
  original : ∃ I J, used d ⊆ I ∧ Literal D.map I J

namespace Ready
variable {D : Run (Perm α) A B} {M : Run (Perm α) (U : Set α) (W : Set α)}

theorem cast (h : Ready D d n c ε) (a : A = A') (b : B = B') :
    Ready (D.changeSets a b) d n c ε := by
  subst A' B'
  exact h

theorem store (h : Ready M d n c ε) : Ready M.store d n c ε := by
  obtain ⟨I,J,sub,q⟩ := h.original
  refine ⟨?_,Accounts.write _ h.accounts h.faithful q sub,
    I,J,sub,q.inside,Literal.translation _ q,fun _ _ _ _ => rfl⟩
  intro g k u v e
  ext x
  by_cases a : x ∈ U
  · exact congrArg Subtype.val (e ⟨x,a⟩)
  exact ((M.map.write_iff g).mp u).2 x a |>.trans (((M.map.write_iff k).mp v).2 x a).symm

theorem reset (h : Ready D d n c ε) : Ready D.reset d n c ε :=
  ((h.cast _ _).store).cast _ _

end Ready

end QIso.PointCode

