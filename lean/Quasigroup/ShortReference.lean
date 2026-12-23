import Quasigroup.WindowConstants

/-!
# A small comparison space in a finite window (§6)

The input has no embedding hypothesis into a group of true values.
The alphabet is presented by short formal vectors and the local
observation rules in Window. We do not count the order of a formal
span as the order of the space of values.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
universe u
variable {Ω : Type*} {G V : Type u} [AddCommGroup G] {W : Window G} {X : Ω → G}
    {p r : ℕ}

theorem Space.exponent [AddCommGroup V] (S : W.Space V r) (hP : ∀ x : G, p • x = 0)
    (hr : 2*r ≤ W.radius) (v : V) : p • v = 0 := by
  apply S.unique
  change W.view (S.rep (p • v)) = W.view (S.rep 0)
  rw [← S.scales hr,hP,S.zero]

variable [Fintype Ω] [Nonempty Ω]

def deficit (W : Window G) (X : Ω → G) :=
  logValues (W.see (Law.plus X X)) - Real.logb 2 (Fintype.card Ω)

theorem deficit_nonneg (h : Letters W X) (room : 1 ≤ W.radius) : 0 ≤ W.deficit X := by
  let μ := Law.uniform Ω
  have hc := W.noise_cond μ μ h.short h.short room room
  have he := hc.symm.le.trans ((μ.prod μ).cond_bounds _ _).2
  rw [deficit]
  apply sub_nonneg.mpr
  rw [← full_entropy _ h.distinct]
  exact he.trans ((μ.prod μ).ent_image _)

theorem sub_bound (h : Letters W X) (neg : ∀ a, ∃ b, W.view (X b) = W.view (-X a))
    (room : 1 ≤ W.radius) :
    logValues (W.see (minus X X)) ≤ Real.logb 2 (Fintype.card Ω) + W.deficit X := by
  have hs : Set.range (W.see (minus X X)) ⊆ Set.range (W.see (Law.plus X X)) := by
    rintro _ ⟨⟨a,b⟩,rfl⟩
    obtain ⟨c,hc⟩ := neg b
    have hr (x : Ω) := (h.short x).trans room
    refine ⟨(a,c),?_⟩
    change W.view (X a+X c) = W.view (X a-X b)
    rw [sub_eq_add_neg]
    exact W.merge (hr _) (hr _) (hr _) ((W.neg _).le.trans (hr _)) rfl hc
  rw [deficit,add_sub_cancel]
  exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Set.ncard_le_ncard hs))

theorem Space.bounds [AddCommGroup V] [Finite V] (S : W.Space V r)
    (h : Letters W X) (neg : ∀ a, ∃ b, W.view (X b) = W.view (-X a))
    (room : 3*r ≤ W.radius) (hr : 2 ≤ r) :
    |logOrder V - Real.logb 2 (Fintype.card Ω)| ≤ S.objective X ∧
      logValues (S.label ∘ X) ≤ S.objective X + W.deficit X := by
  letI := Fintype.ofFinite V
  let μ := Law.uniform Ω
  have hc := S.loss_nonneg μ h.short (by omega) (by omega)
  have he : μ.ent (W.see X) = Real.logb 2 (Fintype.card Ω) := full_entropy _ h.distinct
  rw [Space.loss,he] at hc
  have hn := μ.ent_nonneg (S.label ∘ X)
  have hs := S.log_labels h (b := r) (by omega) (by omega) hr (sub_bound h neg (by omega))
  unfold Space.objective
  unfold μ at hc hn
  rw [abs_le]
  constructor
  · constructor <;> linarith
  · linarith

variable [Fintype G] [Fact p.Prime]

/-- Structural reference theorem. The rightmost inequalities hold with
the original parameters L, a, G, B, r of the manuscript. -/
theorem reference (hP : ∀ x : G, p • x = 0) (h : Letters W X)
    (neg : ∀ a, ∃ b, W.view (X b) = W.view (-X a))
    (room : 3*limit p (W.deficit X) ≤ W.radius) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Finite V)
      (S : W.Space V (limit p (W.deficit X))),
      (∀ v : V, p • v = 0) ∧ S.Generated X ∧
      S.objective X ≤ 5*(limit p (W.deficit X):ℝ)/32 ∧
      |logOrder V - Real.logb 2 (Fintype.card Ω)| ≤ S.objective X ∧
      logValues (S.label ∘ X) ≤ S.objective X + W.deficit X := by
  have hp : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
  have hr := limit_lb hp (W.deficit X)
  obtain ⟨A⟩ := explicit_schedule hp (deficit_nonneg h (by omega))
  obtain ⟨V,g,f,S,inv,low⟩ := good_space hP h A (sub_bound h neg (by omega))
    (by unfold deficit; linarith) room
  exact ⟨V,g,f,S,S.exponent hP (by omega),inv.1,low,S.bounds h neg room (by omega)⟩

end QIso.Entropy.Window
