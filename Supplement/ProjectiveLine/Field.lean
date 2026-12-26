import Supplement.ProjectiveLine.Affine

/-!
# Recovering the field on the affine chart

Conjugates of translations are affine and have no fixed point
unless trivial. They force additivity. Conjugates of the diagonal
elements force multiplicativity first on square multipliers, then
on all scalars by taking differences, including in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ProjectiveLine
open Module Submodule Recognition Realization Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

theorem translation_law (f : K ≃ K) (z : f 0 = 0)
    (h : ∀ c, ∃ a b : K, ∀ t, f (t+c) = a * f t + b) : ∀ t c, f (t+c) = f t + f c := by
  intro t c
  by_cases n : c = 0
  · rw [n,add_zero,z,add_zero]
  obtain ⟨a,b,e⟩ := h c
  have s := e 0
  rw [zero_add,z,mul_zero,zero_add] at s
  have k : a = 1 := by
    by_contra m
    obtain ⟨u,p⟩ := f.surjective (b/(1-a))
    have r : (1-a)*f u = b := by rw [p,mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm m))]
    rw [sub_mul,one_mul] at r
    have l : f (u+c) = f u := by rw [e u,←r,add_sub_cancel]
    exact n (add_eq_left.mp (f.injective l))
  rw [e,k,one_mul,s]

theorem square_law [Finite K] (f : K ≃ K) (z : f 0 = 0) (o : f 1 = 1)
    (add : ∀ t c, f (t+c) = f t + f c)
    (h : ∀ c : K, c ≠ 0 → ∃ a b : K, ∀ t, f (c^2*t) = a * f t + b) :
    ∀ c t, f (c*t) = f c * f t := by
  have sqr (c t : K) : f (c^2*t) = f (c^2)*f t := by
    by_cases n : c = 0
    · rw [n,sq,zero_mul,zero_mul,z,zero_mul]
    obtain ⟨a,b,e⟩ := h c n
    have s := e 0
    rw [mul_zero,z,mul_zero,zero_add] at s
    have m := e 1
    rw [mul_one,o,mul_one,←s,add_zero] at m
    rw [e,←s,add_zero,m]
  intro c t
  obtain ⟨a,b,k⟩ := SL.difference c
  have eq : c+b^2 = a^2 := (sub_eq_iff_eq_add.mp k).symm
  apply add_right_cancel (b := f (b^2*t))
  rw [←add,←add_mul,eq,sqr,sqr,←add_mul,←add,eq]

variable [Finite V] [Finite K] (dim : finrank K V = 2) (large : 3 < Nat.card K)
  {G : Type v} [Group G] {A B : Cover (Special K V) G}
  {e : OrdinaryPoint K V ≃ OrdinaryPoint K V} {C D : Chart K V} {f : K ≃ K}
  (m : Matches (ordinaryAction A) (ordinaryAction B) e) (inf : e C.infinity = D.infinity)
  (act : ∀ t, e (C.point t) = D.point (f t))
include dim m inf act

omit [Finite K] in
theorem transfer {s : K → K} {u : G} (k : ordinaryAction A u C.infinity = C.infinity)
    (g : ∀ t, ordinaryAction A u (C.point t) = C.point (s t)) :
    ∃ a b : K, ∀ t, f (s t) = a*f t+b := by
  have d : ordinaryAction B u D.infinity = D.infinity := by rw [←inf,←m,k]
  obtain ⟨a,b,r⟩ := D.affine B dim u d
  refine ⟨a,b,fun t => D.injective ?_⟩
  rw [←act,←g,m,act,r]

include large in
theorem field (z : f 0 = 0) (o : f 1 = 1) : ∃ σ : K ≃+* K, ∀ t, σ t = f t := by
  have add := translation_law f z (fun c => by
    obtain ⟨u,k,g⟩ := C.translation A large c
    exact transfer dim m inf act (s := fun t => t+c) k g)
  have mul := square_law f z o add (fun c n => by
    obtain ⟨u,k,g⟩ := C.square A large n
    exact transfer dim m inf act (s := fun t => c^2*t) k g)
  exact ⟨{ f with map_add' := add, map_mul' := mul },fun _ => rfl⟩

end QIso.Supplement.ProjectiveLine
