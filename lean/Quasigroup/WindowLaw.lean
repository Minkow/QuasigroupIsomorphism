import Quasigroup.WindowCoords
import Quasigroup.WindowSpan

/-! Exact coset entropy in a local window. In particular the formal
span order never replaces the order of its observed quotient. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {G V Ω : Type*} [AddCommGroup G] [AddCommGroup V]
  {W : Window G} {r s : ℕ}

namespace Space
variable (S : W.Space V r)

theorem read_pair {X : Ω → G} (hx : W.Fits X s) (cap : s+2*r ≤ W.radius)
    (x y : Ω) (a b : V) :
    W.view (X x + S.rep a) = W.view (X y + S.rep b) ↔
      S.label (X x) = S.label (X y) ∧ a+S.coord X x = b+S.coord X y := by
  have size (i : Ω) (u : V) : W.size (X i+S.rep u)+r ≤ W.radius := by
    have := (W.add _ _).trans (Nat.add_le_add (hx i) (S.short u))
    omega
  have at_origin (i : Ω) (u : V) : S.Match (X i+S.rep u) (S.origin X i) (u+S.coord X i) := by
    have h := hx i
    have g := S.origin_size hx i
    exact S.match_trans (y := X i) (by omega) (by omega) (by omega)
      rfl (S.coord_match hx (by omega) (by omega) i)
  have labels (i : Ω) (u : V) : S.label (X i+S.rep u) = S.label (X i) := by
    have h := hx i
    have k := size i u
    exact S.same (i := u) (by omega) (by omega) (by omega) rfl
  have ux := at_origin x a
  have uy := at_origin y b
  constructor
  · intro e
    have he : S.label (X x) = S.label (X y) := by
      rw [← labels x a,← labels y b]
      have g := size x a
      exact S.read_eq (by omega) (size y b) (by omega) e
    rw [S.origin_eq he] at ux
    have ht := S.origin_size hx y
    exact ⟨he,S.unique_match (by omega) (by omega) ux (Eq.trans e uy)⟩
  · rintro ⟨he,k⟩
    rw [S.origin_eq he,k] at ux
    exact Eq.trans ux (Eq.symm uy)

def translatePair (X : Ω → G) : Ω × V ≃ Ω × V where
  toFun a := (a.1,a.2 + S.coord X a.1)
  invFun a := (a.1,a.2 - S.coord X a.1)
  left_inv a := by simp
  right_inv a := by simp

variable [Fintype Ω] (μ : Law Ω)

theorem cond_coord {X : Ω → G} (hx : W.Fits X s) (cap : s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) :
    μ.cond (S.coord X) (S.label ∘ X) = μ.ent (W.see X) - μ.ent (S.label ∘ X) := by
  unfold Law.cond
  exact congrArg (· - _) (μ.change fun a b =>
    (Prod.mk.injEq _ _ _ _).to_iff.trans (S.same_point hx cap hr a b).symm)

theorem drop_identity {X : Ω → G} (hx : W.Fits X s) (cap : 2*s+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) :
    (S.chart hx cap hr).drop μ =
      ((μ.prod μ).ent (W.see (Law.plus X X)) - μ.ent (W.see X)) -
      ((μ.prod μ).ent (S.label ∘ Law.plus X X) - μ.ent (S.label ∘ X)) := by
  unfold FibreChart.drop
  simp only [chart]
  rw [S.cond_coord _ (pair_short hx) (by omega) hr,S.cond_coord _ hx (by omega) hr]
  ring

variable [Fintype V]

theorem flat_law {X : Ω → G} (hx : W.Fits X s) (cap : s+2*r ≤ W.radius) :
    (μ.prod (Law.uniform V)).ent (W.see (Law.plus X S.rep)) =
      μ.ent (S.label ∘ X) + Real.logb 2 (Nat.card V) := by
  rw [Nat.card_eq_fintype_card,← full_entropy (id : V → V) Function.injective_id,
    ← μ.independence (Law.uniform V) _ id]
  apply Law.relabel _ _ (S.translatePair X) (fun _ => rfl)
  intro a b
  rw [Prod.mk.injEq]
  exact S.read_pair hx cap _ _ _ _

end Space

namespace Packed
variable [Fintype G] [Fintype Ω] {D : AddSubgroup G} (B : W.Packed D r)
  {p : ℕ} [Fact p.Prime] (hP : ∀ x : G, p • x = 0)

theorem entropy_sum (μ : Law Ω) {X : Ω → G} (hx : W.Fits X s) (cap : s+2*r ≤ W.radius) :
    W.H (ofVar μ X + flat D) =
      μ.ent ((B.actual hP).label ∘ X) + Real.logb 2 (Nat.card B.Directions) := by
  letI := Fintype.ofFinite B.Directions
  rw [← (B.actual hP).flat_law μ hx cap,flat,add_of,H_of]
  have e : (Law.uniform D).Same (Law.uniform B.Directions) B.project id :=
    uniform_image _ B.onto
  have h := ((same_refl μ X).map₂ e (fun x z => W.view (x+(B.actual hP).rep z))).ent
  refine Eq.trans ?_ h
  exact congrArg (μ.prod (Law.uniform D)).ent (funext fun a =>
    W.merge ((hx a.1).trans (by omega)) ((hx a.1).trans (by omega))
      ((B.short a.2).trans B.cap) (((B.actual hP).short _).trans B.cap)
      rfl (B.lift_law hP a.2).symm)

theorem cost_identity (μ : Law Ω) {X : Ω → G} (hx : W.Fits X s) (cap : 2*s+2*r ≤ W.radius) :
    W.cost (ofVar μ X) D = ((B.actual hP).chart hx (by omega) (by omega)).loss μ ⊤ := by
  rw [Window.cost,B.entropy_sum hP μ hx (by omega),H_of,FibreChart.loss_top]
  simp only [Space.chart,bits,AddSubgroup.card_top]
  rw [(B.actual hP).cond_coord μ hx (by omega) (by omega)]
  ring

end Packed
end QIso.Entropy.Window
