import Quasigroup.HyperbolicClassical

/-! An isometry fixing both axes in a block preserves all coordinates in that block. Isometries fixing complementary blocks commute. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable [DecidableEq I] {A B : Set I}

def Holds (A : Set I) (g : Aut I K) :=
  ∀ i ∈ A, g (pos K i) = pos K i ∧ g (neg K i) = neg K i

theorem Holds.diff (f : Holds A g) (e : Safe s g) (x : V I K) :
    Zeros A (g x - x) := by
  intro i m
  have a := e.form (pos K i) x
  have b := e.form x (neg K i)
  rw [(f i m).1,pos_read,pos_read] at a
  rw [(f i m).2,neg_read,neg_read] at b
  exact ⟨sub_eq_zero.mpr b,sub_eq_zero.mpr (s.σ.injective a)⟩

theorem Holds.all (f : Holds A g) (e : Safe s g) (z : Zeros Aᶜ x) : g x = x := by
  apply Frame.ext_form (s := s)
  intro w
  obtain ⟨y,rfl⟩ := g.surjective w
  have c := apart s (f.diff e y) z
  rw [sub,sub_eq_zero] at c
  rw [e.form,c]

theorem Holds.comm (f : Holds A g) (k : Holds Aᶜ h) (a : Safe s g) (b : Safe s h) :
    Commute g h := by
  apply LinearEquiv.ext
  intro x
  have u := f.all a (k.diff b x)
  have v := k.all b (x := g x-x) (by rw [compl_compl]; exact f.diff a x)
  rw [map_sub] at u v
  change g (h x) = h (g x)
  exact (eq_add_of_sub_eq u).trans ((by abel : h x - x + g x = g x - x + h x).trans
    (eq_add_of_sub_eq v).symm)

omit [Fintype I] in
theorem Holds.fixed_axes {J : Type w} [Fintype J] (e : J ↪ I) :
    Holds (Set.range e) g ↔ g ∈ fixed (axes K e) := by
  constructor
  · intro m
    apply fixed_iff.mpr
    intro z u
    rcases List.mem_append.mp u with l|l
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp l
      exact (m _ ⟨j,rfl⟩).1
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp l
    exact (m _ ⟨j,rfl⟩).2
  intro n
  rintro _ ⟨j,rfl⟩
  exact ⟨fixed_iff.mp n _ (List.mem_append_left _ (List.mem_map.mpr ⟨j,by simp,rfl⟩)),
         fixed_iff.mp n _ (List.mem_append_right _ (List.mem_map.mpr ⟨j,by simp,rfl⟩))⟩

end QIso.Hyperbolic

