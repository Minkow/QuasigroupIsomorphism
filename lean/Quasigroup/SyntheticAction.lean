import Quasigroup.SyntheticExtend

/-! A central motion preserves every parallel class. Its restriction to the affine points is a permutation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}

theorem Good.parallel (a : Ray c i i') (b : Good c i i' j j')
    (d : Good c i i' k k') (r : j ≠ k) : Par j k j' k' := by
  by_cases n : On i.val c j.val
  · by_cases t : On i.val c k.val
    · obtain ⟨o,w⟩ := off_line i c
      obtain ⟨o',y,z⟩ := a.project w
      have L := swap_base n w b.ray.left
      have R := swap_base t w d.ray.left
      exact desargues y b.ray d.ray (b.comp w y z L.ne) (d.comp w y z R.ne) L R r
    exact (b.comp t d.ray (d.off t) r.symm).rev
  exact d.comp n b.ray (b.off n) r

theorem center_parallel (z : j.val = c) (d : Ray c k k') : Par j k j k' := by
  have r : j ≠ k := fun e => d.left (e ▸ z)
  have t : j ≠ k' := fun e => d.right (e ▸ z)
  obtain ⟨p,u⟩ := end_of r
  exact ⟨p,u,u.through (d.on.sub on_right (by rw [← z]; exact on_left)) t⟩

def Extends (c : P.X) (i i' j j' : Pt h) :=
  (j.val = c ∧ j' = j) ∨ Good c i i' j j'

theorem prolong (a : Ray c i i') (j : Pt h) :
    ∃ j', Extends c i i' j j' ∧ (j = i → j' = i') := by
  by_cases t : j = i
  · subst j
    exact ⟨i',Or.inr (Good.initial a),fun _ => rfl⟩
  by_cases z : j.val = c
  · exact ⟨j,Or.inl ⟨z,rfl⟩,fun n => (t n).elim⟩
  obtain ⟨j',b⟩ := extend a z
  exact ⟨j',Or.inr b,fun n => (t n).elim⟩

theorem Extends.parallel (a : Ray c i i') (b : Extends c i i' j j')
    (d : Extends c i i' k k') (r : j ≠ k) : Par j k j' k' := by
  rcases b with ⟨z,rfl⟩|b <;> rcases d with ⟨t,rfl⟩|d
  · exact Par.refl r
  · exact center_parallel z d.ray
  · exact (center_parallel t b.ray).rev
  exact b.parallel a d r

def Dilates (f : Equiv.Perm (Pt h)) := ∀ ⦃i j⦄, i ≠ j → Par i j (f i) (f j)

theorem projective_motion (a : Ray c i i') :
    ∃ f : Equiv.Perm (Pt h), Dilates f ∧ f i = i' ∧
      ∀ j, (j.val = c ∧ f j = j) ∨ Ray c j (f j) := by
  choose g t w using prolong a
  have p (j k : Pt h) : j ≠ k → Par j k (g j) (g k) := Extends.parallel a (t j) (t k)
  have u : Function.Injective g := by
    intro j k e
    by_contra n
    exact (p j k n).symm.ne e
  let f := Equiv.ofBijective g (Finite.injective_iff_bijective.mp u)
  exact ⟨f,fun j k => p j k,w i rfl,fun j => (t j).imp_right Good.ray⟩

end QIso.Geometry.Synthetic

