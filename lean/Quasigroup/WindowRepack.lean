import Quasigroup.WindowGrowth
import Quasigroup.Paired

/-! Shortening representatives while preserving all the labels.
The hypothesis bounds the entropy loss, not the objective value. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Window
open Law Prob
variable {G V Ω : Type*} [AddCommGroup G] [AddCommGroup V] {W : Window G}
    {r s : ℕ} {X : Ω → G}

/-- Only closure under doubling, up to observed equality, is used by
the packing step. -/
structure Letters (W : Window G) (X : Ω → G) : Prop where
  short : W.Fits X 1
  distinct : Function.Injective (W.see X)
  double : ∀ a, ∃ b, W.view (X b) = W.view (X a + X a)

namespace Space
variable (S : W.Space V r)

def recode (f : V → G) (small : ∀ v, W.size (f v) ≤ s)
    (same : ∀ v, W.view (f v) = W.view (S.rep v))
    (hr : r ≤ W.radius) (hs : s ≤ W.radius) : W.Space V s where
  rep := f
  short := small
  zero := (same 0).trans S.zero
  plus x y := ((same _).trans (S.plus x y)).trans
    (W.merge ((small x).trans hs) ((S.short x).trans hr)
      ((small y).trans hs) ((S.short y).trans hr) (same x) (same y)).symm
  unique := fun x y h => S.unique ((same x).symm.trans (Eq.trans h (same y)))

theorem repack_orbit {U : W.Space V s} (same : ∀ v, W.view (U.rep v) = W.view (S.rep v))
    (hr : r ≤ W.radius) (hs : s ≤ W.radius) {x : G} (hx : W.size x ≤ W.radius) :
    U.orbit x = S.orbit x := by
  unfold orbit
  exact congrArg Set.range (funext fun i => W.merge hx hx
    ((U.short i).trans hs) ((S.short i).trans hr) rfl (same i))

theorem repack_eq {U : W.Space V s} (same : ∀ v, W.view (U.rep v) = W.view (S.rep v))
    (hr : r ≤ W.radius) (hs : s ≤ W.radius) {x y : G}
    (hx : W.size x ≤ W.radius) (hy : W.size y ≤ W.radius) :
    U.label x = U.label y ↔ S.label x = S.label y := by
  rw [U.label_eq,S.label_eq,(S.repack_orbit same hr hs hx),(S.repack_orbit same hr hs hy)]

theorem repack_atoms {U : W.Space V s} (same : ∀ v, W.view (U.rep v) = W.view (S.rep v))
    (X : Ω → G) : U.atoms X = S.atoms X := by
  ext i
  simp only [atoms,Set.mem_setOf_eq,same]

theorem repack_word (hx : W.Fits X 1) (cap : 2+r ≤ W.radius)
    (l : List V) (h : ∀ a ∈ l, a ∈ S.atoms X) (len : 2*l.length ≤ W.radius) :
    ∃ g, W.size g ≤ 2*l.length ∧ W.view g = W.view (S.rep l.sum) := by
  induction l with
  | nil => exact ⟨0,W.zero.le,S.zero.symm⟩
  | cons a l ih =>
    rw [List.length_cons] at len
    obtain ⟨g,hg,he⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by omega)
    obtain ⟨i,j,e⟩ := h a List.mem_cons_self
    have hd := (W.sub _ _).trans (Nat.add_le_add (hx i) (hx j))
    refine ⟨X i-X j+g,(W.add _ _).trans ?_,?_⟩
    · rw [List.length_cons]
      omega
    · rw [List.sum_cons,S.plus]
      exact W.merge (by omega) ((S.short _).trans (by omega)) (by omega)
        ((S.short _).trans (by omega)) e he

def alphabet (h : Letters W X) (gen : S.Generated X) (cap : 2+r ≤ W.radius) :
    QIso.Alphabet V where
  T := S.atoms X
  neg := by
    rintro i ⟨a,b,e⟩
    have ei : W.view (-S.rep i) = W.view (S.rep (-i)) := by
      apply (W.translate _ _ (S.rep i) ((W.neg _).le.trans ((S.short _).trans (by omega)))
        ((S.short _).trans (by omega)) ((S.short _).trans (by omega))).mp
      rw [neg_add_cancel,← S.plus,neg_add_cancel,S.zero]
    have hd := (W.sub _ _).trans (Nat.add_le_add (h.short a) (h.short b))
    exact ⟨b,a,by rw [← neg_sub]; exact ((W.negate (by omega)
      ((S.short _).trans (by omega))).mpr e).trans ei⟩
  double := by
    rintro i ⟨a,b,e⟩
    obtain ⟨u,hu⟩ := h.double a
    obtain ⟨v,hv⟩ := h.double b
    have hu' := h.short u
    have hv' := h.short v
    have h₁ := (W.add _ _).trans (Nat.add_le_add (h.short a) (h.short a))
    have h₂ := (W.add _ _).trans (Nat.add_le_add (h.short b) (h.short b))
    have hd := (W.sub _ _).trans (Nat.add_le_add (h.short a) (h.short b))
    have hi := S.short i
    refine ⟨u,v,?_⟩
    rw [S.plus,W.difference (by omega) (by omega) (by omega) (by omega) hu hv,
      add_sub_add_comm]
    exact W.merge (by omega) (by omega) (by omega) (by omega) e e
  gen := gen

variable [Fintype Ω] [Fintype V] [Nonempty Ω]

omit [Fintype V] in
theorem uniform_score (h : Letters W X) :
    S.loss (Law.uniform Ω) X = Entropy.gain (Setoid.ker (S.label ∘ X)) (Nat.card V) := by
  unfold loss Entropy.gain logOrder
  rw [full_entropy _ h.distinct]
  have e : (Law.uniform Ω).ent (S.label ∘ X) =
      Entropy.H Entropy.uniform (Setoid.ker (S.label ∘ X)) := by
    unfold ent Entropy.uniform
    simp only [Law.uniform,one_div]
  rw [e,uniform_entropy]
  ring

theorem large_translate (h : Letters W X) (cap : 2+r ≤ W.radius) (hr : 2*r ≤ W.radius) :
    ∃ Y : Finset V, Y.Nonempty ∧ (∀ x ∈ Y, ∀ y ∈ Y, x-y ∈ S.atoms X) ∧
      (Fintype.card V:ℝ) ≤ 2^(S.loss (Law.uniform Ω) X)*Y.card := by
  let R := Setoid.ker (S.label ∘ X)
  obtain ⟨a,_,big,_⟩ := large_block R (Nat.card V) Nat.card_pos
  let B := block R a
  have same (x y : Ω) (hx : x ∈ B) (hy : y ∈ B) : S.label (X x) = S.label (X y) :=
    R.iseqv.trans (R.iseqv.symm (mem_filter.mp hx).2) (mem_filter.mp hy).2
  have inj : Set.InjOn (S.coord X) B := by
    intro x hx y hy e
    exact h.distinct ((S.same_point h.short (by omega) hr x y).mpr ⟨e,same x y hx hy⟩)
  have ne : B.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,R.iseqv.refl a⟩⟩
  refine ⟨B.image (S.coord X),ne.image _,?_,?_⟩
  · intro x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hi' := h.short i
    have hj' := h.short j
    exact ⟨i,j,(S.match_diff (by omega) (by omega) (by omega)).mp
      (S.coord_sub h.short (by omega) hr _ _ (same i j hi hj))⟩
  · rw [card_image_of_injOn inj,S.uniform_score h]
    rw [Nat.card_eq_fintype_card (α := V)] at big ⊢
    exact big

theorem repack (h : Letters W X) (gen : S.Generated X)
    (cap : 2+r ≤ W.radius) (hr : 2*r ≤ W.radius) (hs : s ≤ W.radius)
    (small : 4*S.loss (Law.uniform Ω) X + 2 ≤ (s:ℝ)) :
    ∃ U : W.Space V s, (∀ v, W.view (U.rep v) = W.view (S.rep v)) ∧ U.Generated X := by
  obtain ⟨Y,ne,diff,large⟩ := S.large_translate h cap hr
  let T := S.alphabet h gen cap
  have get (x : V) : ∃ g, W.size g ≤ s ∧ W.view g = W.view (S.rep x) := by
    have bound := T.short Y ne diff _ large x
    obtain ⟨l,hl,hx,he⟩ := T.shortest x
    rw [← he] at bound
    have le : 2*l.length ≤ s := by exact_mod_cast bound.trans small
    obtain ⟨g,hg,e⟩ := S.repack_word h.short cap l hl (le.trans hs)
    rw [hx] at e
    exact ⟨g,hg.trans le,e⟩
  choose f hf eq using get
  let U := S.recode f hf eq (by omega) hs
  refine ⟨U,eq,?_⟩
  rw [Generated,S.repack_atoms (U := U) eq]
  exact gen

end Space
end QIso.Entropy.Window
