import Quasigroup.SamplerTrace

/-! Enumerate possible partial characters by extending only consistent graphs. The width at every stage is bounded by the order of the group. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
open Fourier Fourier.Greedy Shifts
variable {X : Type u} [AddCommGroup X] [DecidableEq X] {m : ℕ} [NeZero m]

def trials (m : ℕ) [NeZero m] : List X → Finset (Rows X m)
  | [] => {{(0,0)}}
  | x::l => (trials m l).biUnion fun R =>
    (univ.filter fun a => test R x a).image fun a => join R x a

variable [Fintype X] [Module (ZMod m) X]

theorem listed (l : List X) (R : Rows X m) :
    R ∈ trials m l ↔ ∃ f : X →+ ZMod m, table f l = R := by
  induction l generalizing R with
  | nil =>
    rw [trials,mem_singleton]
    exact ⟨fun e => ⟨0,e.symm⟩,fun ⟨_,e⟩ => e.symm⟩
  | cons x l ih =>
    rw [trials,mem_biUnion]
    constructor
    · rintro ⟨S,h,hR⟩
      obtain ⟨g,rfl⟩ := (ih S).mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hR
      have v := (table_ok g l).toClosed
      have w : Good (join (table g l) x a) :=
        ⟨enlarge _ _ v,(test_iff _ _).mp (mem_filter.mp ha).2⟩
      obtain ⟨f,hf⟩ := w.full
      have e : f x = a := hf _ (new_row x a v)
      have q : Extends f (table g l) := fun _ h => hf _ (extends_rows x a h)
      exact ⟨f,by rw [table,e,unique_table q]⟩
    rintro ⟨f,rfl⟩
    exact ⟨_,(ih _).mpr ⟨f,rfl⟩,mem_image.mpr
      ⟨f x,mem_filter.mpr ⟨mem_univ _,witness x (table_extends f l)⟩,rfl⟩⟩

theorem width (l : List X) : (trials m l).card ≤ Fintype.card X := by
  classical
  letI : Fintype (X →+ ZMod m) := Fintype.ofEquiv (Dual X) coordinates
  have eq : trials m l = univ.image (fun f : X →+ ZMod m => table f l) := by
    ext R
    simp only [listed,mem_image,mem_univ,true_and]
  rw [eq]
  exact card_image_le.trans_eq (card_univ.trans row_count)

def maps (m : ℕ) [NeZero m] (xs : List X) : Finset (X → ZMod m) :=
  (trials m xs).image fun R => read R

theorem map_count (xs : List X) : (maps m xs).card ≤ Fintype.card X :=
  card_image_le.trans (width _)

theorem all_maps {xs : List X} (full : ∀ x, x ∈ xs) (f : X →+ ZMod m) :
    ⇑f ∈ maps m xs := by
  refine mem_image.mpr ⟨table f xs,(listed _ _).mpr ⟨f,rfl⟩,?_⟩
  funext x
  exact (table_extends f _ _ (read_in x ⟨f x,recorded _ (full x)⟩)).symm

end QIso.Sampler

