import Quasigroup.WindowSearch

/-!
# Every trial is encoded by a bounded list of differences

Greedy growth stays inside a given trial. Each strict extension buys
a full bit of order. Repeated zero differences provide padding.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy.Window
universe u
variable {Ω : Type*} {G : Type u} [AddCommGroup G]
  {W : Window G} {X : Ω → G} {r k : ℕ} {C D A P E : Set G}

def points (W : Window G) (X : Ω → G) (v : Fin k → Ω × Ω) :=
  Set.range (W.directionCode X ∘ v)

theorem length.zero (hc : W.length r C) : W.view 0 ∈ C := by
  obtain ⟨_,_,_,S,rfl⟩ := hc
  exact S.code_zero

theorem Hull.cons {x : Ω × Ω} {v : Fin k → Ω × Ω}
    (hc : W.Hull r C {W.directionCode X x} E) (he : W.Hull r E (W.points X v) D) :
    W.Hull r C (W.points X (Fin.cons x v)) D := by
  refine ⟨he.ok,hc.base.trans he.base,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero =>
      simp only [Function.comp_apply,Fin.cons_zero]
      exact he.base (hc.contains (Set.mem_singleton _))
    | succ i =>
      simp only [Function.comp_apply,Fin.cons_succ]
      exact he.contains (Set.mem_range_self i)
  · intro B hb bc sub
    have e : W.directionCode X x ∈ B := sub ⟨0,by simp⟩
    apply he.least B hb (hc.least B hb bc (Set.singleton_subset_iff.mpr e))
    rintro _ ⟨i,rfl⟩
    exact sub ⟨i.succ,by simp⟩

theorem length.id_list [Nonempty Ω] (hc : W.length r C) (X : Ω → G) (k : ℕ) :
    ∃ v : Fin k → Ω × Ω, W.Hull r C (W.points X v) C := by
  let a := Classical.arbitrary Ω
  refine ⟨fun _ => (a,a),hc,le_rfl,?_,fun _ _ h _ => h⟩
  rintro _ ⟨i,rfl⟩
  simpa only [Function.comp_apply,directionCode,sub_self] using hc.zero

theorem Hull.generate [Nonempty Ω] (h : W.Hull r C (W.hits X D) D)
    (hc : W.length r C) (hr : r ≤ W.radius)
    (k : ℕ) (bound : orderBits D - orderBits C ≤ k) :
    ∃ v : Fin k → Ω × Ω, W.Hull r C (W.points X v) D := by
  induction k generalizing C with
  | zero =>
    have e : C = D := (show C ≤ D from h.base).eq_or_lt.resolve_right (fun lt => by
      push_cast at bound
      linarith [hc.strict h.ok lt hr])
    rw [← e]
    exact hc.id_list X 0
  | succ k ih =>
    rcases (show C ≤ D from h.base).eq_or_lt with e|lt
    · rw [← e]
      exact hc.id_list X _
    have get : ∃ x, W.directionCode X x ∈ D ∧ W.directionCode X x ∉ C := by
      by_contra! hn
      apply lt.not_ge
      apply h.least C hc le_rfl
      rintro _ ⟨⟨x,rfl⟩,hd⟩
      exact hn _ hd
    obtain ⟨x,hx,ne⟩ := get
    obtain ⟨E,he,le⟩ := h.ok.hull hr h.base (Set.singleton_subset_iff.mpr hx)
    have hlt : C < E := lt_of_le_not_ge he.base (fun bad => ne (bad (he.contains (Set.mem_singleton _))))
    have gen : W.Hull r E (W.hits X D) D :=
      ⟨h.ok,le,h.contains,fun B hb sub keep => h.least B hb (he.base.trans sub) keep⟩
    push_cast at bound
    obtain ⟨v,hv⟩ := ih gen he.ok (by linarith [hc.strict he.ok hlt hr])
    exact ⟨_,he.cons hv⟩

variable [Nonempty Ω] [Fintype Ω] [Fintype G]

theorem options_card (hc : W.length r C) (hr : r ≤ W.radius) (X : Ω → G) :
    (W.options X r C).card ≤ (Fintype.card Ω * Fintype.card Ω)^r := by
  let T := W.options X r C
  have f (D : ↥T) : ∃ v : Fin r → Ω × Ω, W.Hull r C (W.points X v) D.val := by
    have h := option_iff.mp D.property
    exact h.hull.generate hc hr r h.limit
  choose v hv using f
  have inj : Function.Injective v := by
    intro D E e
    apply Subtype.ext
    exact (hv D).unique (e.symm ▸ hv E)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,T]
    using Fintype.card_le_of_injective _ inj

end QIso.Entropy.Window
