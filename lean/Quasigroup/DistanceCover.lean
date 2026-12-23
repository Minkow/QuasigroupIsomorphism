import Quasigroup.DistanceBinomial

/-! A line sum of nonzero support can cost at most a factor p in support. If every such sum vanishes, the same bound follows by looking at all directions from one point. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable [Fact p.Prime]
variable [Fintype X] (F : X → ZMod p)

def nz := univ.filter fun x => F x ≠ 0

omit [AddCommGroup X] [Fact p.Prime] in
theorem member (x : X) : x ∈ nz F ↔ F x ≠ 0 := by simp [nz]

omit [AddCommGroup X] [Fact p.Prime] in
theorem cover (g : X → X) (v : Function.Injective g) :
    (univ.filter fun x => F (g x) ≠ 0).card ≤ (nz F).card :=
  card_le_card_of_injOn g (fun _ h => (member F _).mpr (mem_filter.mp h).2) v.injOn

omit [Fact p.Prime] in
theorem support (h : X) : (nz (line F h)).card ≤ p * (nz F).card := by
  let s (k : ℕ) := univ.filter fun x => F (x+k • h) ≠ 0
  have sub : nz (line F h) ⊆ (range p).biUnion s := by
    intro x t
    have w := (member (line F h) x).mp t
    rw [line] at w
    obtain ⟨k,u,v⟩ := exists_ne_zero_of_sum_ne_zero w
    exact mem_biUnion.mpr ⟨k,u,mem_filter.mpr ⟨mem_univ _,v⟩⟩
  have q (i : ℕ) (_ : i ∈ range p) := cover F (fun x => x+i • h)
    (fun _ _ v => add_right_cancel v)
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ s _ q).trans_eq (by rw [card_range]))

omit [Fintype X] in
theorem another {x : X} (v : F x ≠ 0) (h : X) (y : line F h x = 0) :
    ∃ k ∈ (range p).erase 0, F (x+k • h) ≠ 0 := by
  by_contra! z
  rw [line,sum_eq_single 0] at y
  · exact v (by simpa using y)
  · exact fun b t r => z b (mem_erase.mpr ⟨r,t⟩)
  exact fun u => (u (mem_range.mpr (Fact.out : p.Prime).pos)).elim

variable [Module (ZMod p) X]

theorem flat {x : X} (v : F x ≠ 0) (a : ∀ h, line F h x = 0) :
    Fintype.card X ≤ p * (nz F).card := by
  let s (k : ℕ) := univ.filter fun h => F (x+k • h) ≠ 0
  have sub : univ ⊆ ((range p).erase 0).biUnion s := by
    intro h _
    obtain ⟨k,u,z⟩ := another F v h (a h)
    exact mem_biUnion.mpr ⟨k,u,mem_filter.mpr ⟨mem_univ _,z⟩⟩
  have q (i : ℕ) (j : i ∈ (range p).erase 0) : (s i).card ≤ (nz F).card := by
    obtain ⟨b,c⟩ := mem_erase.mp j
    have r : (i : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun h => (mem_range.mp c).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero b) h)
    apply cover F (fun t => x+i • t)
    intro u w e
    apply smul_right_injective X r
    simpa only [Nat.cast_smul_eq_nsmul] using add_left_cancel e
  rw [← card_univ]
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ s _ q).trans
    (Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans_eq (card_range _))))

end QIso.Distance

