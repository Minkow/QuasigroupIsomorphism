import Quasigroup.BatchRootSides

/-! Make the end and the batch name part of the record. The identity, reverse and composition laws follow from actual local row isomorphisms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchRoot
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

variable {U : Family.Base V G} {M N R : Side α D} {i j l : V.Names} {g h : G}

theorem ident (U : Family.Base V G) (M : Side α D) (i : V.Names) : Allows U M M i i 1 := by
  refine ⟨1,?_,U.identity,Test.localize (Global.refl _ _) _⟩
  rw [map_one,Perm.one_apply]

theorem back (p : Allows U M N i j g) : Allows U N M j i g⁻¹ := by
  haveI : Nonempty α := ⟨V.H.present.choose⟩
  obtain ⟨e,u⟩ := p
  have k := u.2.2.symm
  rw [image U M N i j u] at k
  exact ⟨e⁻¹,by rw [map_inv,←u.1,Perm.inv_apply_self],u.2.1.inv,k⟩

theorem trans (p : Allows U M N i j g) (q : Allows U N R j l h) :
    Allows U M R i l (h*g) := by
  obtain ⟨e,u⟩ := p
  obtain ⟨v,t⟩ := q
  exact ⟨v*e,by rw [map_mul,Perm.mul_apply,u.1,t.1],t.2.1.mul u.2.1,
    u.2.2.trans (g := v) (by rw [image _ _ _ _ _ u]; exact t.2.2)⟩

def relation {T : Type u} (U : Family.Base V G) (L : T → Side α D) :
    Records.Relation G (T × V.Names) where
  allows p q := Allows U (L p.1) (L q.1) p.2 q.2
  ident _ := ident U _ _
  back := back
  compose := trans

def goal (U : Family.Base V G) (M N : Side α D) (i j : V.Names) (r : G) (S : List G) :
    Goal G :=
  let A := relation U (id : Side α D → Side α D)
  Records.point r S (A.tag 1 (M,i)) (A.tag 1 (N,j))

theorem goal_iff (U : Family.Base V G) (M N : Side α D) (i j : V.Names) (r : G) (S : List G) (g : G) :
    (goal U M N i j r S).accepts g ↔ g ∈ coset r (groupOf S) ∧ Allows U M N i j g :=
  and_congr Iff.rfl ((relation U (id : Side α D → Side α D)).original g (M,i) (N,j))
end QIso.BatchRoot

