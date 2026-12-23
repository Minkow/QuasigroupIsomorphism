import Quasigroup.ClusterRelabel
import Quasigroup.InterpolateEquivariant

/-! The upper certificate transfers along changes of coordinates, even for independently ordered input lists. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {U : Type w} [AddCommGroup U] {V : Type t} [AddCommGroup V]
  (a : X ≃+ U) (b : Y ≃+ V) {A F : Finset (X →+ Y)} {B C : Finset (U →+ V)}
  {R : ℕ}
variable (h : Paired a b A B)
include h

omit h in
theorem paired_map (v : Paired a b F C) :
    C = F.map (act a b).toEquiv.toEmbedding := by
  ext f
  obtain ⟨g,rfl⟩ := (act a b).surjective f
  rw [← v g]
  exact (mem_map' _).symm

theorem part_surj {F' : Finset (U →+ V)} (g : F' ∈ parts B R) :
    ∃ F ∈ parts A R, Paired a b F F' := by
  obtain ⟨F,u,v⟩ := match_part a.symm b.symm (turn a b h) g
  exact ⟨F,u,turn a.symm b.symm v⟩

theorem transfer {p r : ℕ} (t : Tight A p r R) : Tight B p r R := by
  constructor
  · have i : parts B R ⊆ (parts A R).image
        (fun F => F.map (act a b).toEquiv.toEmbedding) := by
      intro S v
      obtain ⟨Z,m,g⟩ := part_surj a b h v
      exact mem_image.mpr ⟨Z,m,(paired_map a b g).symm⟩
    exact (card_le_card i).trans_lt (card_image_le.trans_lt t.1)
  intro Z v f hf g hg
  obtain ⟨S,m,i⟩ := part_surj a b h v
  obtain ⟨L,rfl⟩ := (act a b).surjective f
  obtain ⟨M,rfl⟩ := (act a b).surjective g
  rw [change_basis]
  exact t.2 S m L ((i L).mpr hf) M ((i M).mpr hg)

omit h in
theorem qualified [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [DecidableEq X] [DecidableEq Y] [DecidableEq U] [DecidableEq V]
    {P : X → Finset Y} {Q : U → Finset V} {xs : List X} {us : List U}
    (rel : ∀ x y, y ∈ P x ↔ b y ∈ Q (a x)) (fx : ∀ x, x ∈ xs) (fu : ∀ u, u ∈ us)
    (n : ℕ) : Paired a b (Interpolate.slopes n xs P) (Interpolate.slopes n us Q) :=
  fun f => Interpolate.slopes_equiv a b rel fx fu (fun x => (square a b f x).symm)

end QIso.Cluster

