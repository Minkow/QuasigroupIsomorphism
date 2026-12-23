import Quasigroup.GreedyScan

/-! Starting from an embedded copy of the scalar group, construct the values of a retraction by a sequence of bounded searches. -/
set_option autoImplicit false
namespace QIso.Fourier.Greedy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {n : ℕ} [NeZero n]
variable [DecidableEq A] (j : ZMod n →+ A)

def initial : Rows A n := univ.image (fun v => (j v,v))

theorem starts (a : ZMod n) : (j a,a) ∈ initial j :=
  mem_image.mpr ⟨a,mem_univ _,rfl⟩

theorem origin (i : Function.Injective j) : Good (initial j) := by
  constructor
  · constructor
    · simpa using starts j 0
    · intro x a y b
      obtain ⟨u,_,rfl⟩ := mem_image.mp a
      obtain ⟨v,_,rfl⟩ := mem_image.mp b
      exact mem_image.mpr ⟨u+v,mem_univ _,Prod.ext (map_add _ _ _) rfl⟩
    intro x a
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨-u,mem_univ _,Prod.ext (map_neg _ _) rfl⟩
  intro x a h
  obtain ⟨u,_,rfl⟩ := mem_image.mp a
  exact i (h.trans (map_zero j).symm)

theorem initial_size : (initial j).card = n := by
  rw [initial,card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h),card_univ,ZMod.card]

variable [Fintype A] [Module (ZMod n) A] (i : Function.Injective j)
include i

theorem bound (l : List A) : 2^(turns (initial j) l)*n ≤ Fintype.card A := by
  obtain ⟨t,_,_,w⟩ := scan (origin j i) l
  rw [initial_size] at w
  exact w.trans t.size

theorem retract (l : List A) :
    ∃ f : A →+ ZMod n, (∀ t, f (j t) = t) ∧
      ∀ u ∈ l, read (fill (initial j) l) u = f u := by
  obtain ⟨f,w,p⟩ := completes (origin j i) l
  exact ⟨f,fun t => w _ (starts j t),p⟩

end QIso.Fourier.Greedy

