import Quasigroup.SyntheticPlane

/-! Joining one point to a nonempty line-closed set gives another line-closed set. This uses only coplanar incidence. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}

def Closed (S : Finset P.X) : Prop :=
  ∀ ⦃x y z⦄, x ∈ S → y ∈ S → On x y z → z ∈ S

def cone (o : P.X) (S : Finset P.X) := univ.filter fun z => ∃ x ∈ S, On o x z

theorem cone_iff : z ∈ cone a S ↔ ∃ x ∈ S, On a x z := by simp [cone]

theorem into_cone (o : P.X) (h : x ∈ S) : x ∈ cone o S := cone_iff.mpr ⟨x,h,on_right⟩

theorem apex (o : P.X) (h : x ∈ S) : o ∈ cone o S := cone_iff.mpr ⟨x,h,on_left⟩

theorem Closed.cone (h : Closed S) (o : P.X) : Closed (cone o S) := by
  intro a b c u v w
  obtain ⟨x,i,f⟩ := cone_iff.mp u
  obtain ⟨y,j,g⟩ := cone_iff.mp v
  by_cases n : x = y
  · subst y
    exact cone_iff.mpr ⟨x,i,w.sub f g⟩
  by_cases m : o = c
  · subst c
    exact apex o i
  have k : P.R.Has {x,y,o} c := w.join
    (f.join (P.R.member (by simp)) (P.R.member (by simp)))
    (g.join (P.R.member (by simp)) (P.R.member (by simp)))
  obtain ⟨z,e,r⟩ := meet n m k
  by_cases t : z = o
  · subst z
    have t : On x y c := k.replace (Has3 on_left on_right e)
    exact into_cone _ (h i j t)
  exact cone_iff.mpr ⟨z,h i j e,r.spin (Ne.symm t)⟩

def Proper (S : Finset P.X) := S.Nonempty ∧ Closed S ∧ ∃ x, x ∉ S

theorem proper_single (x : P.X) : Proper {x} := by
  obtain ⟨y,t⟩ := avoid (S := {x}) ((P.R.cap _).trans (by simp))
  refine ⟨singleton_nonempty _,?_,y,fun s => t (P.R.member s)⟩
  intro a b c u v w
  obtain rfl := mem_singleton.mp u
  obtain rfl := mem_singleton.mp v
  exact mem_singleton.mpr (on_self.mp w).symm

end QIso.Geometry.Synthetic

