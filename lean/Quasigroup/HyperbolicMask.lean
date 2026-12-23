import Quasigroup.HyperbolicBlock

/-! Translate axis constraints into a set of previously aligned coordinates. All choices are independent of ambient enumeration order. -/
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

def slots (K : Type u) [Field K] (A : Set I) : List (V I K) :=
  axes K (Function.Embedding.subtype (· ∈ A))

theorem mask : Holds A g ↔ g ∈ fixed (slots K A) := by
  have t := Holds.fixed_axes (g := g) (Function.Embedding.subtype (· ∈ A))
  rwa [show Set.range (Function.Embedding.subtype (· ∈ A)) = A from Subtype.range_coe] at t

theorem vacant (s : Shape K) (m : Zeros A x) : Free s (slots K A) x := by
  intro z u
  rcases List.mem_append.mp u with n|n
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp n
    change s.form x (pos K j.val) = 0
    apply symm
    rw [pos_read,(m _ j.property).2,map_zero]
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp n
  change s.form x (neg K j.val) = 0
  rw [neg_read,(m _ j.property).1]

omit [Fintype I] in
theorem outside (K : Type u) [Field K] {i : I} (e : i ∉ A) :
    Zeros A (pos K i) ∧ Zeros A (neg K i) := by
  have h (j : I) (m : j ∈ A) : (Pi.single i 1 : I → K) j = 0 :=
    Pi.single_eq_of_ne (fun t : j = i => e (t ▸ m)) _
  exact ⟨fun j m => ⟨h j m,rfl⟩,fun j m => ⟨rfl,h j m⟩⟩

theorem preserves (a : Safe s g) (t : Holds A g) (e : Free s (slots K A) x) :
    Free s (slots K A) (g x) := by
  intro y m
  have v := a.form x y
  rw [fixed_iff.mp (mask.mp t) y m] at v
  exact v.trans (e _ m)

theorem outside_pair (s : Shape K) (A : Set I) (T : List (V I K))
    (room : 2*T.length < Fintype.card (↥(Aᶜ : Set I))) :
    ∃ u v, Pair s u v ∧ Free s T u ∧ Free s T v ∧
      Free s (slots K A) u ∧ Free s (slots K A) v := by
  obtain ⟨a,b,c,m,n,w⟩ := window s T (Function.Embedding.subtype (· ∈ Aᶜ)) room
  have f (i : I) (t : i ∈ A) : a i = 0 ∧ b i = 0 :=
    w i (by rintro ⟨j,rfl⟩; exact j.property t)
  exact ⟨_,_,c,m,n,vacant s (fun i t => ⟨(f i t).1,rfl⟩),vacant s (fun i t => ⟨rfl,(f i t).2⟩)⟩

end QIso.Hyperbolic

