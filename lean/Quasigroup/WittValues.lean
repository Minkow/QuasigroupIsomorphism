import Quasigroup.WittModel

/-! Propagate values by the quadratic subtraction law. A consistent table projects injectively to X, so its length bounds the number of strict growth steps. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [AddCommGroup K] [AddCommGroup X]

namespace Values
variable (B : X → X → K)

def difference (x y : X × K) : X × K :=
  (x.1-y.1,x.2+y.2-B x.1 y.1)

def extend (T : Finset (X × K)) :=
  T ∪ T.biUnion (fun x => T.image (difference B x))

theorem inside (T : Finset (X × K)) : T ⊆ extend B T :=
  Finset.subset_union_left

theorem member (T : Finset (X × K)) (z : X × K) :
    z ∈ extend B T ↔ z ∈ T ∨ ∃ x ∈ T, ∃ y ∈ T, difference B x y = z := by
  simp only [extend,Finset.mem_union,Finset.mem_biUnion,Finset.mem_image]

def loop : ℕ → Finset (X × K) → Finset (X × K)
  | 0, T => T
  | n+1, T =>
    let U := extend B T
    if U = T then T else loop n U

theorem stays (n : ℕ) (T : Finset (X × K)) : T ⊆ loop B n T := by
  induction n generalizing T with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    simp only [loop]
    split
    · exact Finset.Subset.refl _
    exact (inside B _).trans (ih _)

variable {B} {q : X → K}

def Sound (q : X → K) (T : Finset (X × K)) :=
  ∀ z ∈ T, z.2 = q z.1

omit [AddCommGroup K] [AddCommGroup X] in
theorem Sound.bound [Finite X] {T : Finset (X × K)} (h : Sound q T) :
    T.card ≤ Nat.card X := by
  letI := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card,←Finset.card_univ]
  apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
  intro x u y v e
  exact Prod.ext e ((h x u).trans ((congrArg q e).trans (h y v).symm))

variable (l : ∀ x y, q (x-y) = q x + q y - B x y)
include l

theorem grows {T : Finset (X × K)} (h : Sound q T) : Sound q (extend B T) := by
  intro z m
  rcases (member B T _).mp m with a|⟨x,u,y,v,rfl⟩
  · exact h _ a
  change x.2+y.2-B x.1 y.1 = q (x.1-y.1)
  rw [l,h x u,h y v]

theorem complete [Finite X] (n : ℕ) (T : Finset (X × K)) (h : Sound q T)
    (budget : Nat.card X ≤ n + T.card) :
    Sound q (loop B n T) ∧ extend B (loop B n T) = loop B n T := by
  induction n generalizing T with
  | zero =>
    have a := (grows l h).bound
    exact ⟨h,(Finset.eq_of_subset_of_card_le (inside B T) (by omega)).symm⟩
  | succ n ih =>
    simp only [loop]
    split
    · exact ⟨h,by assumption⟩
    rename_i ne
    have a := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨inside B T,Ne.symm ne⟩)
    exact ih _ (grows l h) (by omega)

end Values

end QIso.Polar

