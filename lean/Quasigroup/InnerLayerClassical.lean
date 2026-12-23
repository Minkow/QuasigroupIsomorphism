import Quasigroup.InnerLayerTest
import Quasigroup.SteinbergClosed
import Quasigroup.HyperbolicClosed

/-! Lift only the Levi copy. Perfect central extensions of the isometry group may have arbitrary center and need not be universal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation.InnerLayer
open Subgroup Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W] {H R S : Subgroup G}
    {p a b : ℕ} {π : G →* W}
set_option maxHeartbeats 550000

open Corners Planes.PlanarSL
variable {C : Type u} [Group C]

open Matrix Planes Hyperbolic Parabolic
variable {K : Type u} [Field K] [Finite K] {m n : ℕ} [Fact p.Prime] [CharP K p]

theorem special_closed (K : Type u) [Field K] [Finite K] (n : ℕ) (h : 5 ≤ n) :
    Closed (SpecialLinearGroup (Fin n) K) :=
  Steinberg.Cover.sl_closed _ K (by rw [Fintype.card_fin]; exact h)

variable (dim : n = 4*m) (large : 18 ≤ n)
    (threshold : a^8 < 2^(n-2)) (ratio : a*10 ≤ m^2*b)
include dim large threshold ratio

theorem linear_tests : Tests (SpecialLinearGroup (Fin n) K) p a b := by
  intro Y _ _ f s pf c
  let e := MulEquiv.ofBijective f
    ⟨(MonoidHom.ker_eq_bot_iff f).mp (special_closed K n (by omega) f s pf c),s⟩
  let h := Weighted.regroupSL K (N := Fin n) ((Fintype.card_fin n).trans dim)
  let r : Full K (Fin m) →* Y := e.symm.toMonoidHom.comp h.toMonoidHom
  exact ⟨⟨K,m,by omega,dim ▸ threshold,ratio,r,(enough K (Fin m) p
    (by rw [Fintype.card_fin]; omega)).map r (e.symm.surjective.comp h.surjective)⟩⟩

theorem form_tests {s : Shape K} (sign : p = 2 → s.η = -1) :
    Tests (elementaryGroup s (Fin n)) p a b := by
  intro Y _ _ f sur pf c
  let E := elementaryGroup s (Fin n)
  let g := E.subtype.comp f
  have h : Central g.ker := by
    have e : g.ker = f.ker := by
      ext x
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,
        map_eq_one_iff E.subtype E.subtype_injective]
    rwa [e]
  have im : g.range = E := by
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr sur,← MonoidHom.range_eq_map,range_subtype]
  have inc : (levi (I := Fin n) s).range ≤ g.range := by
    rw [im]
    rintro _ ⟨L,rfl⟩
    exact levi_mem s L
  obtain ⟨l,comm⟩ := Closed.lifts (special_closed K n (by omega))
    (Ordinary.perfect_sl (by rw [Fintype.card_fin]; omega) K) g h (levi s) inc
  let e : Fin n ≃ Fin 2 × PairIndex (Fin m) := Fintype.equivOfCardEq (by
    simp [PairIndex]; omega)
  exact ⟨⟨K,m,by omega,dim ▸ threshold,ratio,l.comp (planeOrder e K).toMonoidHom,
    levi_coverage e (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
      sign h im pf l comm⟩⟩

end QIso.Separation.InnerLayer

