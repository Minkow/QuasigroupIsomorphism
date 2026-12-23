import Quasigroup.GridPanelMove
import Quasigroup.SignedEmbed

/-! Two prime-field shears in either orientation give the prescribed marker. The negative orientation exchanges the indices and negates the coefficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GridPanel
open Matrix Planes Planes.PlanarSL SliceLift
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {p m r l : ℕ} [Fact p.Prime] [CharP K p]
set_option maxHeartbeats 920000
set_option synthInstance.maxSize 8000

open Hyperbolic SignedPanel
variable (e : I ≃ Fin 2 × PairIndex (Fin m)) (h : 6*r ≤ 4*m)

open Parabolic Parabolic.Side Detection Signed
variable {G : Type w} [Group G] {s : Shape K} [DistribMulAction G (V I K)]
    (f : SpecialLinearGroup I K →* G)

def Plays (s : Shape K) (f : SpecialLinearGroup I K →* G) :=
  ∀ {i j : I}, ∀ ij : i ≠ j, ∀ x : K,
    acts (V I K) (f (BlockTest.move K ij x)) = parallel s i j x

def row (p : ℕ) [Fact p.Prime] [CharP K p] (t : Fin 3) :=
  ((f.comp (axes e h K p)).comp (place p r t)).range

variable (b : Fin r) (law : Plays s f)
include law

theorem plays (t : Fin 3) {a c : Fin 2} (ac : a ≠ c) (x : ZMod p) :
    ∃ g ∈ row e h f p t, acts (V I K) g =
      parallel s (positions e h b (t,a)) (positions e h b (t,c)) (ZMod.castHom (dvd_refl p) K x) := by
  let y := BlockTest.move (ZMod p) (show (a,b) ≠ (c,b) from fun u => ac (congrArg Prod.fst u)) x
  refine ⟨f (axes e h K p (place p r t y)),⟨y,rfl⟩,?_⟩
  unfold y
  rw [key e h b t ac,law]

theorem step_on (t : Fin 3) (d : Side) {a c : Fin 2} (ac : a ≠ c)
    (x : ZMod p) (y : K) (eq : ZMod.castHom (dvd_refl p) K x = y) (fix : s.σ y = y) :
    ∃ g ∈ row e h f p t, acts (V I K) g =
      Signed.step s d (positions e h b (t,a)) (positions e h b (t,c)) y := by
  cases d
  · rw [Signed.step_pos,←eq]
    exact plays e h f b law t ac x
  rw [Signed.step_neg,fix,←eq,←map_neg]
  exact plays e h f b law t ac.symm (-x)

end QIso.GridPanel

