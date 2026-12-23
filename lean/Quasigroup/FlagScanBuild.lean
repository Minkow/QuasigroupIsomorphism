import Quasigroup.FlagScanJoin

/-! An executable composition series using cyclic subspaces and genuine quotient actions. The fuel bounds the dimension. Every failed search certifies irreducibility, and successful splits strictly decrease dimension on both sides. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

/-- Supply the materialised carrier to the quotient equality test once. -/
@[noinline] def inTable {X : Type u} [DecidableEq X] (T : Finset X) :
    DecidablePred (fun x => x ∈ T) := fun x => inferInstanceAs (Decidable (x ∈ T))

variable (S : List G) (gen : groupOf S = ⊤)

abbrev Builder (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] (n : ℕ) :=
  ∀ (V : Type u) [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    [FiniteDimensional (ZMod p) V], Deck V → finrank (ZMod p) V ≤ n → Equipped p G V

def bottom (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] : Builder p G 0 := by
  intro X _ _ _ _ _ h
  haveI : Subsingleton X := not_nontrivial_iff_subsingleton.mp
    (fun t => (not_lt.mpr h) (finrank_pos_iff.mpr t))
  exact Equipped.nil p G

def next {n : ℕ} (work : Builder p G n) : Builder p G (n+1) := by
  intro X _ _ _ _ A sm
  letI := A.dec
  letI := A.present
  by_cases h : Fintype.card X ≤ 1
  · haveI : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp h
    exact Equipped.nil p G
  haveI : Nontrivial X := not_subsingleton_iff_nontrivial.mp
    (mt Fintype.card_le_one_iff_subsingleton.mpr h)
  cases w : proper S A.entries with
  | none =>
    have q : ¬ Reducible (⊤ : Subgroup G) p X := by
      rw [←gen,←reducible_iff S p A.all,w]
      simp
    exact Equipped.leaf A q
  | some x =>
    let D := (closed S x).space S p
    letI : DecidablePred (· ∈ D) := inTable (cyclic S x)
    obtain ⟨a,b,c⟩ := proper_space S p w
    have v : InvariantUnder G D.toAddSubgroup := fun g => a ⟨g,gen.ge (Subgroup.mem_top _)⟩
    have pos := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr b)
    rw [finrank_bot] at pos
    change 0 < finrank (ZMod p) D at pos
    have mid : finrank (ZMod p) D < finrank (ZMod p) X := Submodule.finrank_lt c
    have t := D.finrank_quotient_add_finrank
    letI := Finest.sub v
    letI := action v
    exact Equipped.join v (work D (A.below D) (by omega))
      (work (X ⧸ D) (A.above D) (by omega))

def run (p : ℕ) [Fact p.Prime] (S : List G) (gen : groupOf S = ⊤) :
    (n : ℕ) → Builder p G n
  | 0 => bottom p G
  | n+1 => next S gen (run p S gen n)

end QIso.FlagScan

