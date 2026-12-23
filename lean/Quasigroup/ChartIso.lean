import Quasigroup.WalkMap
import Quasigroup.ChartSelector

/-! A rank-preserving relabelling that preserves negation induces
a unique additive map between the two selected tables. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.Atlas
open Words
universe u
variable {A B V U : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]
    [DecidableEq B] [Zero B] [InvolutiveNeg B]
    {P : Atlas A} {Q : Atlas B} {s r : ℕ}
    (room : P.Room s) (target : Q.Room s) (hs : 2 ≤ s)
    (e : A ≃ B) (zero : e 0 = 0) (neg : ∀ x, e (-x) = -(e x))
    (rank : ∀ T, P.R.r T = Q.R.r (T.image (Term.rename e)))

include e zero neg rank in
theorem transport (x y : Multiset A) (hx : x.card ≤ s) (hy : y.card ≤ s) :
    (rules room hs).same x y ↔ (rules target hs).same (x.map e) (y.map e) := by
  have h := Walk.relabel_test e rank zero room target (x+opp y)
    (by rw [Multiset.card_add,opp_len]; omega)
  have he : (opp y).map e = opp (y.map e) := by
    unfold opp
    rw [Multiset.map_map,Multiset.map_map]
    exact congrArg (fun f => Multiset.map f y) (funext neg)
  rw [Multiset.map_add,he] at h
  exact h

def wordIso (zero : e 0 = 0) (neg : ∀ x, e (-x) = -(e x))
    (rank : ∀ T, P.R.r T = Q.R.r (T.image (Term.rename e))) :
    Words.Iso (rules room hs) (rules target hs) :=
  ⟨e,transport room target hs e zero neg rank⟩

variable [Fintype A] [Fintype B] [AddCommGroup V] [Finite V] [AddCommGroup U] [Finite U]

include zero neg rank in
theorem natural (T : Table (rules room hs) V r) (Z : Table (rules target hs) U r)
    (ht : T.Greatest) (hz : Z.Greatest) (fit : 2*r ≤ s) :
    ∃! f : V ≃+ U, ∀ v, (rules target hs).same ((T.rep v).map e) (Z.rep (f v)) :=
  Table.natural (wordIso room target hs e zero neg rank) Z ht hz fit (by omega)

end QIso.Geometry.Atlas
