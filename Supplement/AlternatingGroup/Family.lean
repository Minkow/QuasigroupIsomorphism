import Supplement.AlternatingGroup.Generation
import Supplement.AlternatingGroup.Stability
import Supplement.AlternatingGroup.Triangle

/-!
# A family of three-cycles covering the letters

The image of the generating family moves every letter. Fix a base
cycle. A cycle moving a letter outside its support must share an
oriented edge with it. It can move only one such outside letter.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

universe v
variable {A : Type v}

structure Family (F : A → Perm I) : Prop where
  cycles : ∀ i, (F i).IsThreeCycle
  products : ∀ i j, i ≠ j → (F i * F j)^2 = 1
  moves : ∀ z, ∃ i, F i z ≠ z

theorem cover (h : 5 ≤ Fintype.card I) (ab : a ≠ b)
    (e : MulAut (alternatingGroup I)) (z : I) :
    ∃ i, (e (spoke ab i)).val z ≠ z := by
  by_contra! all
  let H : Subgroup (alternatingGroup I) := {
    carrier := {x | (e x).val z = z}
    one_mem' := by simp
    mul_mem' := by
      intro x y hx hy
      change (e x).val z = z at hx
      change (e y).val z = z at hy
      change (e (x*y)).val z = z
      rw [map_mul]
      exact (congrArg (e x).val hy).trans hx
    inv_mem' := by
      intro x hx
      change (e x).val z = z at hx
      change (e x⁻¹).val z = z
      rw [map_inv]
      exact Perm.inv_eq_iff_eq.mpr hx.symm }
  have full : H = ⊤ := generate ab all
  have fixed (x : alternatingGroup I) : x.val z = z := by
    obtain ⟨t,rfl⟩ := e.surjective x
    exact (show t ∈ H by rw [full]; trivial)
  obtain ⟨i⟩ := third ab h
  by_cases u : z = a
  · subst z
    exact ab ((fixed (spoke ab i)).symm.trans (first ab i))
  by_cases v : z = b
  · subst z
    exact (mem_rest.mp i.property).2 ((second ab i).symm.trans (fixed (spoke ab i)))
  let j : ↥(rest a b) := ⟨z,mem_rest.mpr ⟨u,v⟩⟩
  exact u ((fixed (spoke ab j)).symm.trans (last ab j))

theorem image_family (h : 5 ≤ Fintype.card I) (ab : a ≠ b)
    {e : MulAut (alternatingGroup I)} (r : ∀ x : alternatingGroup I,
      x.val.IsThreeCycle → (e x).val.IsThreeCycle) :
    Family (fun i => (e (spoke ab i)).val) := by
  refine ⟨fun i => r _ (three ab i),?_,cover h ab e⟩
  intro i j ij
  have t := congrArg e (product ab i j ij)
  rw [map_pow,map_mul,map_one] at t
  exact congrArg Subtype.val t

namespace Family
variable {F : A → Perm I} {o i : A} {z : I}

abbrev outside (f : Perm I) := f.supportᶜ

theorem fixed_base (w : z ∈ outside (F o)) : F o z = z :=
  notMem_support.mp (mem_compl.mp w)

theorem different (w : z ∈ outside (F o)) (t : F i z ≠ z) : i ≠ o :=
  fun u => t (u.symm ▸ fixed_base w)

variable (s : Family F)
include s

theorem connects (w : z ∈ outside (F o)) (t : F i z ≠ z) :
    F o (F i z) = F i (F i z) :=
  (triangle (s.cycles i) t).shared (s.products o i (different w t).symm) (fixed_base w)

theorem inside (w : z ∈ outside (F o)) (t : F i z ≠ z) :
    F i z ∈ (F o).support ∧ F i (F i z) ∈ (F o).support := by
  have a := s.connects w t
  have u := (triangle (s.cycles i) t).pq
  refine ⟨mem_support.mpr (fun e => u (e.symm.trans a)),mem_support.mpr ?_⟩
  exact fun e => u ((F o).injective (a.trans e.symm))

theorem unique_outside (w : z ∈ outside (F o)) (t : F i z ≠ z)
    {y : I} (h : y ∈ outside (F o)) (m : F i y ≠ y) : y = z := by
  by_contra u
  obtain ⟨v,l⟩ := s.inside w t
  exact m ((triangle (s.cycles i) t).fixed (s.cycles i) u
    (fun e => mem_compl.mp h (e.symm ▸ v)) (fun e => mem_compl.mp h (e.symm ▸ l)))

end Family

end QIso.Supplement.AltAction
