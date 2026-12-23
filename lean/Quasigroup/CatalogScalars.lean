import Quasigroup.CatalogBranch

/-! Screen a target before constructing its table of phases. All tallies and the diagonal check refer to the given target, including targets with no transporter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Fourier Predictor Score Shared
variable {X : Type a} [AddCommGroup X] [Fintype X]
    {Y : Type b} [AddCommGroup Y] [Fintype Y]
    {C : Type c} [Fintype C] {Z : Type s} [NeZero n]
    {M : AddSubgroup (Form X)} {N : AddSubgroup (Form Y)} {E : X ≃+ Y}
    [Module (ZMod n) X] [Module (ZMod n) Y]
    (c : Z ↪ (C → Bool)) {f : X → Z} {g : Y → Z}

def scalars (n : ℕ) [NeZero n] [Module (ZMod n) Y] (N : AddSubgroup (Form Y))
    (g : Y → Z) (m k : ℕ) : Finset (Predictor.Pair n Y) :=
  if a : Fintype.card N ≤ 2^k ∧ Predictor.Regular n N then
    pool (indicators c g) (start (Palette.enumeration _) a.2 (Palette.all _)) m
  else ∅

omit [Module (ZMod n) X] [Fintype X] in
theorem scalars_eq (r : Predictor.Regular n N) (l : Fintype.card N ≤ 2^k) :
    (scalars c n N g m k : Set (Predictor.Pair n Y)) = rated n N c g m := by
  rw [scalars,dif_pos ⟨l,r⟩]
  exact labels _

omit [Module (ZMod n) X] [Fintype X] [Module (ZMod n) Y] [Fintype C] in
theorem one_scalar (h : Clean (rated n N c g m) (slots N))
    {v w : Predictor.Pair n Y} (x : v ∈ rated n N c g m)
    (y : w ∈ rated n N c g m) (q : v.2 = w.2) : v = w := by
  have u := faithful (M := N) (fun _ (i : _ ∈ rated n N c g m) => i.1) h
  have t := AddSubgroup.subset_closure x
  have l := AddSubgroup.subset_closure y
  exact congrArg Subtype.val (@u ⟨_,t⟩ ⟨_,l⟩ q)

def lookupPhase (n : ℕ) [NeZero n] [Module (ZMod n) Y] (N : AddSubgroup (Form Y))
    (g : Y → Z) (m k : ℕ) (q : Query Y) :=
  (pick (scalars c n N g m k) (fun v => Sum.inr v.2 = q)).map Prod.fst

theorem found_phase (a : Reindex.Aligned E M N)
    (z : ∀ x, g (E x) = f x) (r : Predictor.Regular n M) (l : Fintype.card M ≤ 2^k)
    (u : Clean (rated n M c f m) (slots M)) {v : Predictor.Pair n X}
    (w : v ∈ rated n M c f m) :
    lookupPhase c n N g m k (.inr (Assembly.castForm E v.2)) = some (v.1 ∘ E.symm) := by
  have size := (Fintype.card_congr a.maps).le.trans l
  have i (y : Predictor.Pair n Y) :
      y ∈ scalars c n N g m k ↔ y ∈ rated n N c g m := by
    rw [← scalars_eq c (a.reg r) size]
    exact Iff.rfl
  have b := preserved (n := n) (c := c) (k := m) a z
  have t := b.clean u
  rw [a.amount] at t
  have y := (b.reverse v).mpr w
  unfold lookupPhase
  rw [found (P := fun x : Predictor.Pair n Y =>
    (Sum.inr x.2 : Query Y) = .inr (Assembly.castForm E v.2)) ((i _).mpr y) (by rfl) (fun _ h j =>
    one_scalar c t ((i _).mp h) y (Sum.inr.inj j))]
  rfl

end QIso.Catalog

