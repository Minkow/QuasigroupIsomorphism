import Quasigroup.HyperbolicDisjoint

/-! A list of two axes per index forces the coordinate support to avoid the entire chosen block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

variable [DecidableEq I]

def pos (K : Type u) [Field K] (i : I) : V I K := high (Pi.single i 1)
def neg (K : Type u) [Field K] (i : I) : V I K := low (Pi.single i 1)

theorem pos_read (s : Shape K) (i : I) (z : V I K) :
    s.form (pos K i) z = s.σ (z.2 i) := by
  rw [pos,high_left,single_dotProduct,one_mul]
  rfl

theorem neg_read (s : Shape K) (i : I) (z : V I K) :
    s.form z (neg K i) = z.1 i := by
  have t : bar s (Pi.single i 1) = Pi.single i 1 := by
    ext j
    by_cases h : j = i
    · subst j
      simp [bar]
    simp [bar,h]
  rw [neg,low_right,t,dotProduct_single,mul_one]

theorem standard (s : Shape K) (i : I) : Pair s (pos K i) (neg K i) := by
  refine ⟨null_high _ _,null_low _ _,?_⟩
  rw [neg_read]
  exact Pi.single_eq_same _ _

variable {J : Type w} [Fintype J]

def axes (K : Type u) [Field K] (e : J ↪ I) : List (V I K) :=
  Finset.univ.toList.map (pos K ∘ e) ++ Finset.univ.toList.map (neg K ∘ e)

omit [Fintype I] in
theorem axes_length (K : Type u) [Field K] (e : J ↪ I) :
    (axes K e).length = 2*Fintype.card J := by simp [axes,two_mul]

theorem away_axes (e : J ↪ I) (f : Free s (axes K e) x) : Zeros (Set.range e) x := by
  rintro _ ⟨j,rfl⟩
  have m := f.append.1 (pos K (e j)) (List.mem_map.mpr ⟨j,by simp,rfl⟩)
  have n := f.append.2 (neg K (e j)) (List.mem_map.mpr ⟨j,by simp,rfl⟩)
  have t := symm m
  rw [pos_read,map_eq_zero_iff _ s.σ.injective] at t
  rw [neg_read] at n
  exact ⟨n,t⟩

end QIso.Hyperbolic

