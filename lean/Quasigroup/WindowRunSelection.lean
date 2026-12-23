import Quasigroup.WindowRunOptimal
import Quasigroup.WindowRunLocal

/-! Transfer the letter conditions and the comparison witness to the normalized short-word view. The parameter r stays fixed throughout. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
variable [AddCommGroup G] {W : Window G} {C : Finset G}
variable {U : Window G} {V : Type u} [AddCommGroup V] {X : Ω → G}
namespace Agreement
variable (a : Agreement W U r) (S : W.Space V r)
include a

variable [Fintype Ω] [Nonempty Ω]

theorem selection (Q : W.Selection X r) : U.Selection X r := by
  have hx := Q.letters.short
  have p := Q.large
  refine ⟨⟨a.fits hx,?_,?_⟩,?_,p,a.room',?_⟩
  · intro x y h
    exact Q.letters.distinct ((a.valid ((hx x).trans (by omega)) ((hx y).trans (by omega))).mpr h)
  · intro x
    obtain ⟨y,t⟩ := Q.letters.double x
    exact ⟨y,(a.valid ((hx y).trans (by omega))
      ((W.add _ _).trans ((Nat.add_le_add (hx x) (hx x)).trans (by omega)))).mp t⟩
  · intro x
    obtain ⟨y,t⟩ := Q.neg x
    exact ⟨y,(a.valid ((hx y).trans (by omega))
      ((W.neg _).le.trans ((hx x).trans (by omega)))).mp t⟩
  obtain ⟨_,⟨Y,g,f,T,rfl⟩,low⟩ := Q.comparison
  exact ⟨_,(a.transfer T).feasible,(a.price T (by omega) hx).symm.trans_le low⟩

omit [Fintype Ω] [Nonempty Ω] in
theorem dictionary {L : List G} (short : ∀ x ∈ L, W.size x ≤ r)
    (hit : ∀ x, W.size x ≤ r → ∃ y ∈ L, W.view y = W.view x) :
    ∀ x, U.size x ≤ r → ∃ y ∈ L, U.view y = U.view x := by
  intro x h
  rw [a.size] at h
  obtain ⟨y,d,e⟩ := hit x h
  exact ⟨y,d,(a.valid ((short y d).trans (by omega)) (h.trans (by omega))).mp e⟩

end Agreement

end QIso.WindowRun

