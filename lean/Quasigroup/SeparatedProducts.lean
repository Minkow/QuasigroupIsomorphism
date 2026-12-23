import Quasigroup.ProductFibres

/-! Separated neighbourhoods force coordinatewise recovery. This
argument only needs distinct entries within each chosen tuple. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Prefix
universe u v
variable {X : Type u} [DecidableEq X] {Y : Type v} {R : Rank X}
    {k K : ℕ} {p t w : Fin k → X} {f : (Fin k → X) → Y}

theorem Separated.matching (sep : R.Separated k p) (recovers : R.Recovers k f)
    (ta : ∀ i, R.Neighbor (2*k) (p i) (t i))
    (wa : ∀ i, R.Neighbor (2*k) (p i) (w i)) (eq : f t = f w) (i : Fin k) :
    R.Has {w i} (t i) := by
  have inj : Function.Injective t :=
    fun a b e => by_contra fun ne => (sep _ _ ne _ _ (ta a) (ta b)).1 e
  apply shrink_recovery (recovers t w (List.nodup_ofFn.mpr inj) eq i) (others_size t w i)
  intro y hy edge
  rcases mem_union.mp hy with a|b
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp a)
    by_cases e : i = j
    · exact mem_singleton.mpr (congrArg w e.symm)
    have z := sep i j e _ _ (ta i) (wa j)
    exact (edge.elim z.1 z.2).elim
  obtain ⟨ne,b⟩ := mem_erase.mp b
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp b)
  have z := sep i j (fun e => ne (congrArg t e.symm)) _ _ (ta i) (ta j)
  exact (edge.elim z.1 z.2).elim

variable [Fintype X]
def neighbors (R : Rank X) (k : ℕ) (x : X) := univ.filter (R.Neighbor (2*k) x)
def RichGraph (R : Rank X) (k K : ℕ) :=
  ∀ x, (∃ y, R.Neighbor (2*k) x y) → Fintype.card X ≤ K*(R.neighbors k x).card

theorem choices_mass (rich : R.RichGraph k K) (start : ∀ i, ∃ y, R.Neighbor (2*k) (p i) y) :
    Fintype.card X^k ≤ K^k * (Fintype.piFinset (fun i => R.neighbors k (p i))).card := by
  have h := prod_le_prod' (s := (univ : Finset (Fin k))) (f := fun _ => Fintype.card X)
    (g := fun i => K*(R.neighbors k (p i)).card) (fun i _ => rich (p i) (start i))
  rwa [prod_mul_distrib,prod_const,prod_const,card_univ,Fintype.card_fin,
    ← Fintype.card_piFinset (fun i => R.neighbors k (p i))] at h

theorem crowded [DecidableEq Y] [Fintype Y] (recovers : R.Recovers k f) (small : R.Thin K)
    (rich : R.RichGraph k K) (limit : K^k*(K^k * Fintype.card Y) < Fintype.card X^k) :
    R.Crowded k := by
  intro p start sep
  let B := Fintype.piFinset (fun i => R.neighbors k (p i))
  have inB (a : Fin k → X) (ha : a ∈ B) (i) : R.Neighbor (2*k) (p i) (a i) :=
    (mem_filter.mp (Fintype.mem_piFinset.mp ha i)).2
  have high : B.card ≤ K^k*Fintype.card Y :=
    product_fibres B f (fun b i => univ.filter (R.Has {b i}))
      (fun a ha b hb e i => mem_filter.mpr
        ⟨mem_univ _,sep.matching recovers (inB _ ha) (inB _ hb) e i⟩)
      (fun _ _ _ => small _)
  exact limit.not_ge ((choices_mass rich start).trans (Nat.mul_le_mul_left _ high))

end QIso.Geometry.Rank
