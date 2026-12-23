import Quasigroup.WindowJoin

/-! Transfer of the support and doubling estimates to every new quotient.
There is no assumption that the quotient of a uniform input is uniform. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {Ω G V : Type*} [AddCommGroup G] [AddCommGroup V] {W : Window G}
    {X : Ω → G} {r b : ℕ}

namespace Letters
variable (h : Letters W X)

include h in
theorem cancel (room : 1 ≤ W.radius) (x u v : Ω)
    (he : W.view (X x-X u) = W.view (X x-X v)) : u = v := by
  rw [sub_eq_add_neg,sub_eq_add_neg,add_comm (X x),add_comm (X x)] at he
  have e (a : Ω) := (h.short a).trans room
  exact h.distinct ((W.negate (e u) (e v)).mp
    ((W.translate _ _ _ ((W.neg _).le.trans (e u)) ((W.neg _).le.trans (e v)) (e x)).mp he))

end Letters

namespace Space
variable (S : W.Space V r) {cap : 2*b+r ≤ W.radius} {hr : 2*r ≤ W.radius}

theorem separate (h : Letters W X) (cap : 2*b+r ≤ W.radius) (hr : 2*r ≤ W.radius)
    (hb : 2 ≤ b) (x y u v : Ω) (e : W.view (X x-X u) = W.view (X y-X v))
    (same : S.label (X u) = S.label (X v)) :
    S.label (X x) = S.label (X y) := by
  let Q := S.reduce cap hr
  have fit (a c : Ω) := (W.sub _ _).trans (Nat.add_le_add (h.short a) (h.short c))
  have h₁ := fit x u
  have h₂ := fit y v
  have k := S.read_eq (by omega) (by omega) hr e
  have f := Q.merge (x := X x-X u) (y := X y-X v) (a := X u) (b := X v)
    (h₁.trans hb) (h₂.trans hb) ((h.short _).trans (by exact (show 1 ≤ b by omega)))
    ((h.short _).trans (by exact (show 1 ≤ b by omega))) k same
  rw [sub_add_cancel,sub_add_cancel] at f
  exact f

variable [Fintype Ω]

theorem translate_class (h : Letters W X) (cap : 2*b+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (hb : 2 ≤ b) (a : Ω) :
    Nat.card (Set.range (S.label ∘ X)) * count (Setoid.ker (S.label ∘ X)) a ≤
      Nat.card (Set.range (W.see (minus X X))) := by
  let Z := S.label ∘ X
  let rep (y : Set.range Z) : Ω := Classical.choose y.property
  have hyr (y : Set.range Z) : Z (rep y) = y.val := Classical.choose_spec y.property
  let B := block (Setoid.ker Z) a
  let F (p : Set.range Z × ↥B) : Set.range (W.see (minus X X)) :=
    ⟨W.view (X (rep p.1) - X p.2.val),(rep p.1,p.2.val),rfl⟩
  have hB (u : B) : Z a = Z u.val := (mem_filter.mp u.property).2
  have hf : Function.Injective F := by
    rintro ⟨x,u⟩ ⟨y,v⟩ e
    have hh : W.view (X (rep x) - X u.val) = W.view (X (rep y) - X v.val) := congrArg Subtype.val e
    have he : x = y := by
      apply Subtype.ext
      rw [← hyr,← hyr]
      exact S.separate h cap hr hb _ _ _ _ hh ((hB u).symm.trans (hB v))
    subst y
    exact Prod.ext rfl (Subtype.ext (h.cancel (by omega) _ _ _ hh))
  have k := Nat.card_le_card_of_injective F hf
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := ↥B),Fintype.card_coe] at k
  exact k

variable [Nonempty Ω]

theorem log_labels (h : Letters W X) (cap : 2*b+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (hb : 2 ≤ b) {K : ℝ}
    (hs : logValues (W.see (minus X X)) ≤ Real.logb 2 (Fintype.card Ω) + K) :
    logValues (S.label ∘ X) ≤ (Law.uniform Ω).ent (S.label ∘ X) + K := by
  let R := Setoid.ker (S.label ∘ X)
  obtain ⟨a,ha,_,_⟩ := large_block R 1 (by decide)
  have p : (0:ℝ) < Nat.card (Set.range (S.label ∘ X)) := Nat.cast_pos.mpr Nat.card_pos
  have q : (0:ℝ) < count R a := Nat.cast_pos.mpr (count_pos _ _)
  have k := S.translate_class h cap hr hb a
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (mul_pos p q)
    (show (Nat.card (Set.range (S.label ∘ X)):ℝ) * count R a ≤
      Nat.card (Set.range (W.see (minus X X))) by exact_mod_cast k)
  rw [Real.logb_mul p.ne' q.ne'] at h₁
  have e : (Law.uniform Ω).ent (S.label ∘ X) = Entropy.H Entropy.uniform R := by
    unfold ent Entropy.uniform
    simp only [Law.uniform,one_div]
    rfl
  rw [e,uniform_entropy]
  unfold logValues at hs ⊢
  linarith [mean_bound R ha]

theorem initial_gap (h : Letters W X) {K : ℝ}
    (hg : logValues (W.see (Law.plus X X)) ≤ Real.logb 2 (Fintype.card Ω) + K) :
    ((Law.uniform Ω).prod (Law.uniform Ω)).ent (W.see (Law.plus X X)) -
      (Law.uniform Ω).ent (W.see X) ≤ K := by
  rw [full_entropy _ h.distinct]
  exact sub_le_iff_le_add'.mpr (((Law.uniform Ω).prod _).ent_image _ |>.trans hg)

theorem quotient_bounds [Fintype G] (h : Letters W X) (cap : 2*b+r ≤ W.radius)
    (hr : 2*r ≤ W.radius) (hb : 2 ≤ b) {K : ℝ}
    (hd : logValues (W.see (minus X X)) ≤ Real.logb 2 (Fintype.card Ω) + K)
    (hg : logValues (W.see (Law.plus X X)) ≤ Real.logb 2 (Fintype.card Ω) + K) :
    let μ := Law.uniform Ω
    let Q := S.reduce cap hr
    logValues (Q.see X) ≤ μ.ent (Q.see X) + K ∧
      (μ.prod μ).ent (Q.see (minus X X)) - μ.ent (Q.see X) ≤ 2*K := by
  intro μ Q
  refine ⟨S.log_labels h cap hr hb hd,?_⟩
  have hn := (Q.fits_of μ X 1).mpr h.short
  have hh := Q.self_le hn hn hb
  rw [Q.distance_self μ X,Window.gap,add_of,H_of,H_of] at hh
  have he := S.delta_nonneg μ h.short (by omega) hr
  unfold delta at he
  have hi := initial_gap h hg
  change (μ.prod μ).ent (W.see (Law.plus X X)) - μ.ent (W.see X) ≤ K at hi
  change 0 ≤ ((μ.prod μ).ent (W.see (Law.plus X X)) - μ.ent (W.see X)) -
    ((μ.prod μ).ent (Q.see (Law.plus X X)) - μ.ent (Q.see X)) at he
  linarith

end Space
end QIso.Entropy.Window
