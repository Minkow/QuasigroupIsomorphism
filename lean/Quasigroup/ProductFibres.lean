import Quasigroup.OrbitFold

/-! Count tuples one coordinate at a time inside an output fibre.
The coarse bound k^k replaces a count of orderings. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Prefix
universe u v
variable {X : Type u} [DecidableEq X] {Y : Type v} [DecidableEq Y] {R : Rank X}
    {x : X} {S T : Finset X} {k K n : ℕ} {t w : Fin k → X} {f : (Fin k → X) → Y}

theorem shrink_recovery (inside : R.Has S x) (size : S.card+1 ≤ k)
    (cover : ∀ y ∈ S, x = y ∨ R.Edge k x y → y ∈ T) : R.Has T x := by
  by_cases e : x ∈ S
  · exact R.member (cover x e (Or.inl rfl))
  obtain ⟨C,c,xc,sub⟩ := circuit_from e inside
  apply (c.close xc).up
  intro y hy
  obtain ⟨ne,yc⟩ := mem_erase.mp hy
  exact cover y ((mem_insert.mp (sub yc)).resolve_left ne) (Or.inr
    ⟨ne.symm,C,c,xc,yc,(card_le_card sub).trans ((card_insert_le _ _).trans size)⟩)

omit [DecidableEq Y] in
theorem isolated_match (recovers : R.Recovers k f) (none : ∀ x y, ¬ R.Neighbor (2*k) x y)
    (free : R.Adds ∅ (List.ofFn t)) (eq : f t = f w) (i : Fin k) :
    ∃ j, R.Has {w j} (t i) := by
  let V := (List.ofFn t).toFinset
  have mem : t i ∈ V := List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have fill : R.r V = V.card := by
    have e := free
    rw [Adds,union_empty,empty,add_zero] at e
    exact le_antisymm (R.cap _) ((List.ofFn t).toFinset_card_le.trans_eq e.symm)
  have live := Scene.basis_nonloop fill mem
  have recover := recovers t w free.nodup eq i
  rcases direction_or_edge live recover (others_size t w i) with ⟨a,ha,link⟩|⟨a,_,edge⟩
  · rcases mem_union.mp ha with member|own
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp member)
      exact ⟨j,link.yx⟩
    have sub : ({a} : Finset X) ⊆ V := singleton_subset_iff.mpr (mem_of_mem_erase own)
    exact (no_dependence fill sub mem (by simpa using (mem_erase.mp own).1.symm) link.yx).elim
  exact (none _ _ edge).elim

theorem product_fibres [Fintype Y] (B : Finset (Fin k → X)) (f : (Fin k → X) → Y)
    (F : (Fin k → X) → Fin k → Finset X)
    (cover : ∀ a ∈ B, ∀ b ∈ B, f a = f b → ∀ i, a i ∈ F b i)
    (size : ∀ b ∈ B, ∀ i, (F b i).card ≤ K) :
    B.card ≤ K^k*Fintype.card Y := by
  refine (card_le_mul_card_image B (f := f) (K^k) ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card (subset_univ _)).trans_eq card_univ))
  intro y hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  conv => rhs; rw [← Fintype.card_fin k,← card_univ]
  apply label_count _ (fun i a => a i)
  · intro a _ b _ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,mem_univ _,hi⟩
  intro i _
  refine (card_le_card ?_).trans (size b hb i)
  apply image_subset_iff.mpr
  exact fun a ha => cover a (mem_filter.mp ha).1 b hb (mem_filter.mp ha).2 i

variable [Fintype X] [Fintype Y]

def Thin (R : Rank X) (K : ℕ) := ∀ x, tally (R.Has {x}) ≤ K

theorem free_upper (recovers : R.Recovers k f) (none : ∀ x y, ¬ R.Neighbor (2*k) x y)
    (small : R.Thin K) :
    tally (fun t : Fin k → X => R.Adds ∅ (List.ofFn t)) ≤ (k*K)^k*Fintype.card Y := by
  let U (b : Fin k → X) := univ.biUnion (fun j => univ.filter (R.Has {b j}))
  apply product_fibres _ f (fun b _ => U b)
  · intro a ha b _ eq i
    obtain ⟨j,linked⟩ := isolated_match recovers none (mem_filter.mp ha).2 eq i
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,linked⟩⟩
  intro b _ _
  have cap := card_biUnion_le_card_mul univ (fun j => univ.filter (R.Has {b j})) K
    (fun _ _ => small _)
  rwa [card_univ,Fintype.card_fin] at cap

end QIso.Geometry.Rank
