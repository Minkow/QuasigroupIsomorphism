import Quasigroup.CubicOrbit
import Mathlib.Tactic.FinCases

/-! A nonzero triple product has a simultaneous weight in the
intersection of the three images. That weight varies in each row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {M : Type z} [AddCommGroup M]
variable {A : Fin 3 × I → End M} {r : K → End M} {v : M} {a b : I} {p d : ℕ}

def tri (f : Fin 3 → End M) := f 0 * f 1 * f 2

def compareRows (A : Fin 3 × I → End M) (a b : I) (i : Fin 3) :=
  A (i,a) - A (i,b)

theorem in_images (f : Fin 3 → End M) (comm : ∀ i j, Commute (f i) (f j))
    (x : M) (i : Fin 3) : ∃ y, tri f x = f i y := by
  have h : ∃ g, tri f = f i * g := by
    fin_cases i
    · exact ⟨_,mul_assoc _ _ _⟩
    · exact ⟨f 0*f 2,by rw [tri,(comm 0 1).eq,mul_assoc]; rfl⟩
    exact ⟨f 0*f 1,((comm 0 2).mul_left (comm 1 2)).eq⟩
  obtain ⟨g,e⟩ := h
  exact ⟨g x,by rw [e]; rfl⟩

theorem cubic_zero [Fintype I] [Finite M] (h : Spectrum A r) (rows : RowScalar A r)
    (prime : p.Prime) (size : Nat.card M = p^d)
    (small : Nat.card M < p^(Fintype.card I ^ 3))
    (sep : ∀ i, separate (A (i,a)) (A (i,b))) :
    tri (compareRows A a b) = 0 := by
  let f := compareRows A a b
  have comm (i j) : Commute (f i) (f j) :=
    ((h.axes _ _).sub_right (h.axes _ _)).sub_left ((h.axes _ _).sub_right (h.axes _ _))
  let P := fun v => ∀ i, ∃ y, v = f i y
  have st (t k x) (m : P x) : P ((A t-r k) x) := by
    intro i
    obtain ⟨y,rfl⟩ := m i
    have u : Commute (A t-r k) (f i) :=
      ((h.axes _ _).sub_right (h.axes _ _)).sub_left
        ((h.mixed _ _).symm.sub_right (h.mixed _ _).symm)
    exact ⟨_,congrArg (fun g : End M => g y) u.eq⟩
  apply AddMonoidHom.ext
  intro x
  change tri f x = 0
  by_contra nz
  obtain ⟨v,m,t,c,e⟩ := h.witness st (in_images f comm x) nz
  have k (i) : A (i,a) v ≠ A (i,b) v := by
    obtain ⟨y,rfl⟩ := m i
    exact fun x => t (sep i y x)
  exact small.not_ge (cubic h rows prime size k e)

end QIso.Planes
