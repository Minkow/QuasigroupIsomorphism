import Quasigroup.HyperbolicCovariance

/-! All roots in a perpendicular space, with the same ambient field and the same two signed halves throughout. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

def Free (s : Shape K) (S : List (V I K)) (u : V I K) := ∀ z ∈ S, s.form u z = 0

theorem Free.smul (h : Free s S u) (t : K) : Free s S (t • u) :=
  fun z m => by rw [scale,h z m,mul_zero]

theorem Free.neg (h : Free s S u) : Free s S (-u) := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem Free.add (h : Free s S u) (k : Free s S v) : Free s S (u+v) :=
  fun z m => by rw [s.form_add,h z m,k z m,add_zero]

theorem Free.sub (h : Free s S u) (k : Free s S v) : Free s S (u-v) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Free.of_cons (e : Free s (a::S) u) : s.form u a = 0 ∧ Free s S u :=
  ⟨e a List.mem_cons_self,fun z m => e z (List.mem_cons_of_mem _ m)⟩

theorem Free.cons (e : Free s S u) (h : s.form u a = 0) : Free s (a::S) u := by
  intro z m
  rcases List.mem_cons.mp m with rfl | t
  · exact h
  exact e z t

theorem Free.append {T : List (V I K)} (e : Free s (S++T) u) :
    Free s S u ∧ Free s T u :=
  ⟨fun z m => e z (List.mem_append_left _ m),fun z m => e z (List.mem_append_right _ m)⟩

def roots (s : Shape K) (S : List (V I K)) : Set (Aut I K) :=
  {g | ∃ u v, Free s S u ∧ Free s S v ∧ ∃ f : Flat s u v, f.aut = g}

def group (s : Shape K) (S : List (V I K)) := Subgroup.closure (roots s S)

def fixed (S : List (V I K)) : Subgroup (Aut I K) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h a b z t
    exact (congrArg g (b z t)).trans (a z t)
  inv_mem' := by
    intro g a z t
    exact (congrArg (fun v => g⁻¹ v) (a z t).symm).trans (cancel' _ _)

omit [Fintype I] in
theorem fixed_iff : g ∈ fixed S ↔ ∀ z ∈ S, g z = z := Iff.rfl

theorem root_inv (s : Shape K) (S : List (V I K)) :
    ∀ g ∈ roots s S, g⁻¹ ∈ roots s S := by
  rintro _ ⟨u,v,a,b,t,rfl⟩
  exact ⟨u,-v,a,b.neg,t.minus,t.inv.symm⟩

theorem Flat.root (f : Flat s u v) (a : Free s S u) (b : Free s S v) :
    f.aut ∈ roots s S := ⟨u,v,a,b,f,rfl⟩

theorem Flat.mem (f : Flat s u v) (a : Free s S u) (b : Free s S v) :
    f.aut ∈ group s S := Subgroup.subset_closure (f.root a b)

end QIso.Hyperbolic

