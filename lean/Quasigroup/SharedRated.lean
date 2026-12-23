import Quasigroup.SharedPolar
import Quasigroup.ReindexErrors

/-! An intrinsic set of phase and polarization pairs. A zero kernel for the short-word test gives uniqueness of the phase above each transported polarization, including in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Fourier Shifts Predictor Score
variable {X : Type s} [AddCommGroup X] [Fintype X] {Y : Type t} [AddCommGroup Y] [Fintype Y]
  {C : Type a} [Fintype C] {Z : Type b} [NeZero n]
  {M : AddSubgroup (Form X)} {N : AddSubgroup (Form Y)}
  {c : Z ↪ (C → Bool)} {f₀ : X → Z} {g₀ : Y → Z} {E E' : X ≃+ Y}

def rated (n : ℕ) [NeZero n] (M : AddSubgroup (Form X)) (c : Z ↪ (C → Bool))
    (f : X → Z) (k : ℕ) : Set (Predictor.Pair n X) :=
  {v | v ∈ valid n M ∧ ∃ i, passes (indicators c f i) v.1 1 k = true}

theorem labels [Module (ZMod n) X] (O : Origin n M) :
    (pool (indicators c f₀) O k : Set (Predictor.Pair n X)) = rated n M c f₀ k := by
  ext v
  exact belongs _ _

omit [Fintype C] in
theorem preserved (a : Reindex.Aligned E M N) (z : ∀ x, g₀ (E x) = f₀ x) :
    Reindex.Matched E (rated n M c f₀ k) (rated n N c g₀ k) := by
  intro v
  simp only [rated,Set.mem_setOf_eq,Reindex.eligible a]
  apply and_congr_right
  intro _
  exact exists_congr fun i => by
    rw [Reindex.same E (indicators c f₀ i) (indicators c g₀ i)
      (fun x => by simp only [indicators,z]) (Reindex.pair E v).1 v.1 (fun _ => rfl)]

omit [Fintype C] in
theorem unique (u : Clean (rated n M c f₀ k) (slots M))
    (a : Reindex.Aligned E M N) (z : ∀ x, g₀ (E x) = f₀ x)
    (a' : Reindex.Aligned E' M N) (z' : ∀ x, g₀ (E' x) = f₀ x)
    {v : Predictor.Pair n X} (m : v ∈ rated n M c f₀ k)
    (i : Assembly.castForm E v.2 = Assembly.castForm E' v.2) :
    v.1 ∘ E.symm = v.1 ∘ E'.symm := by
  have w := preserved (n := n) (c := c) (k := k) a z
  have w' := preserved (n := n) (c := c) (k := k) a' z'
  have o := w.clean u
  rw [a.amount] at o
  have t := faithful (M := N) (fun _ (h : _ ∈ rated n N c g₀ k) => h.1) o
  have h := AddSubgroup.subset_closure ((w.reverse v).mpr m)
  have h' := AddSubgroup.subset_closure ((w'.reverse v).mpr m)
  have l : (⟨_,h⟩ : AddSubgroup.closure (rated n N c g₀ k)) = ⟨_,h'⟩ :=
    @t ⟨_,h⟩ ⟨_,h'⟩ i
  exact congrArg (fun x => x.val.1) l

end QIso.Shared

