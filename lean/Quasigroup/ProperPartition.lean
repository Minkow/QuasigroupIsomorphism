import Quasigroup.PairClosure

/-! Try adding a pair from the domain. Keep the merge only when
the resulting invariant equivalence still has more than one class. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

structure Proper (S : List G) (D : Finset X) (R : Finset (X × X)) : Prop
    extends Partition S D R where
  separate : R ≠ D ×ˢ D

structure Maximal (S : List G) (D : Finset X) (R : Finset (X × X)) : Prop
    extends Proper S D R where
  largest : ∀ W, Proper S D W → R ⊆ W → W = R

theorem diagonal (inv : Invariant S D) (size : 1 < D.card) : Proper S D D.diag := by
  constructor
  · constructor
    · rintro ⟨x,y⟩ m
      obtain ⟨a,rfl⟩ := (show x ∈ D ∧ x = y from mem_diag.mp m)
      exact mem_product.mpr ⟨a,a⟩
    · exact fun x m => mem_diag.mpr ⟨m,rfl⟩
    · intro x y m
      have t : x = y := (mem_diag.mp m).2
      exact t ▸ (show (x,x) ∈ D.diag from mem_diag.mpr ⟨(mem_diag.mp m).1,rfl⟩)
    · intro x y z h k
      exact mem_diag.mpr ⟨(mem_diag.mp h).1,Eq.trans (mem_diag.mp h).2 (mem_diag.mp k).2⟩
    intro g hg x y h
    exact mem_diag.mpr ⟨inv g hg x (mem_diag.mp h).1,congrArg (g • ·) (mem_diag.mp h).2⟩
  obtain ⟨x,hx,y,hy,n⟩ := Finset.one_lt_card.mp size
  exact fun e => n (mem_diag.mp (show (x,y) ∈ D.diag by rw [e]; exact mem_product.mpr ⟨hx,hy⟩)).2

def candidate (S : List G) (D : Finset X) (R : Finset (X × X)) (p : X × X) :=
  decide (p ∉ R ∧ saturate S D (insert p R) ≠ D ×ˢ D)

def probe (S : List G) (U : List X) (R : Finset (X × X)) :=
  (U.product U).find? (candidate S U.toFinset R)

def coarsen (S : List G) (U : List X) (R : Finset (X × X)) :=
  match probe S U R with
  | none => R
  | some p => saturate S U.toFinset (insert p R)

variable {U : List X}

theorem accepted {p : X × X} (h : probe S U R = some p) :
    p ∈ U.toFinset ×ˢ U.toFinset ∧ p ∉ R ∧
    saturate S U.toFinset (insert p R) ≠ U.toFinset ×ˢ U.toFinset := by
  have e := List.find?_some h
  refine ⟨?_,of_decide_eq_true e⟩
  obtain ⟨x,y⟩ := p
  have v := List.mem_product.mp (List.mem_of_find?_eq_some h)
  exact mem_product.mpr ⟨List.mem_toFinset.mpr v.1,List.mem_toFinset.mpr v.2⟩

theorem improves (inv : Invariant S U.toFinset) (h : Proper S U.toFinset R) :
    R ⊆ coarsen S U R ∧ Proper S U.toFinset (coarsen S U R) := by
  rw [coarsen]
  cases e : probe S U R with
  | none => exact ⟨Subset.rfl,h⟩
  | some p =>
    obtain ⟨m,_,ne⟩ := accepted e
    have sub := insert_subset_iff.mpr ⟨m,h.sub⟩
    exact ⟨Subset.trans (subset_insert _ _) (sat_contains S sub),saturate_part inv sub,ne⟩

end QIso.Soluble
