import Quasigroup.PhaseScanEncoding
import Quasigroup.TranslationLayer

/-! The orbit and every increment are intrinsic to the action. Neither a presentation for the abelian layer nor freeness is used. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable {A : Type w} [AddCommGroup A] [AddAction A X]
    {d : Shifts.Normalizer G A X} (r : d.Represents (groupOf S))
include r

theorem on_orbit {y : X} : y ∈ orbit S x ↔ name A y = name A x := by
  rw [name_eq]
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨a,t⟩ := r.sound g g.property
    exact ⟨a,(t.2 x).symm⟩
  rintro ⟨a,rfl⟩
  obtain ⟨g,hg,t⟩ := r.onto a
  exact ⟨⟨g,hg⟩,t.2 x⟩

omit [NeZero n] in
theorem by_addition {f : X → ZMod n} (e : S.length = L.length) (h : Compatible x S L f)
    (a : A) {y : X} (hy : name A y = name A x) :
    f (a +ᵥ y) = (f (a +ᵥ x)-f x) + f y := by
  obtain ⟨g,hg,t⟩ := r.onto a
  obtain ⟨p,hp,hg'⟩ := (projection e).ge hg
  change p.1 = g at hg'
  rw [←t.2,←t.2,←hg',h.word e hp _ ((on_orbit r).mpr hy),h.word e hp _ (start S x),
    add_sub_cancel_right]

omit [NeZero n] in
theorem from_row (i : Row A X (ZMod n)) (e : i.pos = name A x) :
    Compatible x S (encode x S i.value) i.value := by
  intro p m y hy
  obtain ⟨hp,v⟩ := encoded m
  obtain ⟨a,t⟩ := r.sound p.1 (subset_closure hp)
  rw [v,t.2,t.2,i.shift ((on_orbit r).mp hy |>.trans e.symm),i.shift e.symm,
    add_sub_cancel_right]

end QIso.PhaseScan

