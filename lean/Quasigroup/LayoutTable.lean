import Quasigroup.Subtable
import Quasigroup.StageAction
import Quasigroup.Equivariant
import Quasigroup.BatchForcing

/-! The generated table of a positive exit, with its permanent root
and the subset of generators described by the selected labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Glue
universe u v w
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {M k h C s z : ℕ} {G : OrbitData P Ω C M}
    {vy : VeblenYoung.{v}}

namespace OrbitData
variable (G : OrbitData P Ω C M)
def known := {x | G.index x = G.root}
structure Valid : Prop where
  closed : P.Closed G.known
  size : G.known.ncard = M
end OrbitData

namespace Stage
open ZScale
variable {H : Stage P} (slow : H.Slow z)

theorem known : (data slow).known = ↑H.S := Set.ext H.root_iff

theorem valid : (data slow).Valid :=
  ⟨by rw [known]; exact H.closed,by rw [known,Set.ncard_coe_finset]⟩

theorem Arrow.valid {β : Type w} [Fintype β] {Q : Table β} {K : Stage Q}
    (f : Arrow H K) : (f.target slow).Valid := by
  have e : (f.target slow).known = ↑K.S := Set.ext K.root_iff
  exact ⟨by rw [e]; exact K.closed,by rw [e,Set.ncard_coe_finset,f.card]⟩

end Stage
namespace Layout
variable (L : Layout G A s k h vy)
abbrev Indices := ↥(L.U.D.ambient.part (2*k) L.U.start)
def starts (D : Finset L.Indices) :=
  {x | x ∈ G.known ∨ ∃ i ∈ D, G.index x = (L.embedding i).val}

theorem started (D : Finset L.Indices) :
    P.gen (L.starts D) = ↑(L.U.H.generated L.embedding D) := by
  ext x
  simp only [OrbitRows.generated,coe_filter,Set.mem_setOf_eq,mem_univ,true_and,
    L.U.same_index,L.U.same_root]
  rfl

theorem original : P.gen (L.starts L.picked) = ↑L.extension := L.started _

theorem has_root : G.known ⊆ ↑L.extension :=
  fun _ hx => L.original.subset (P.seed _ (Or.inl hx))

abbrev table := P.restrict L.K1.1

def base (ok : G.Valid) : Stage L.table where
  S := univ.filter fun x => x.val ∈ G.known
  present := by
    obtain ⟨x,hx⟩ := card_pos.mp (G.positive.trans_le (G.low G.root))
    have a : x ∈ G.known := (mem_filter.mp hx).2
    exact ⟨⟨x,L.has_root a⟩,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  closed := fun _ _ hx hy =>
    mem_filter.mpr ⟨mem_univ _,ok.closed (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩

variable (ok : G.Valid)

theorem in_base (x : ↥L.extension) : x ∈ (L.base ok).S ↔ x.val ∈ G.known :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem base_size : (L.base ok).S.card = M := by
  have e : (↑(L.base ok).S : Set ↥L.extension) = Subtype.val ⁻¹' G.known := Set.ext (L.in_base ok)
  rw [← Set.ncard_coe_finset,e,← Set.ncard_image_of_injOn
    (Subtype.val_injective.injOn (s := Subtype.val ⁻¹' G.known)),
    Table.preimage_inside L.has_root, ok.size]

def generators := (Subtype.val : ↥L.extension → α) ⁻¹' L.starts L.picked

theorem generates : L.table.gen L.generators = Set.univ := Table.all_inside L.K1.1 L.original

def positions (x : ↥L.extension) : Set L.selected.V :=
  {a | ∃ i ∈ L.picked, G.index x.val = (L.embedding i).val ∧
    L.selected.labels.atName (L.U.F.label i) a}

def colors := Setoid.ker (fun x : ↥L.extension => (x.val ∈ G.known,L.positions x))

theorem match_color (x y : ↥L.extension) :
    L.colors x y ↔ (x.val ∈ G.known ↔ y.val ∈ G.known) ∧ L.positions x = L.positions y := by
  rw [colors,Setoid.ker_def,Prod.mk.injEq,eq_iff_iff]

theorem permanent : Permanent ↑(L.base ok).S L.colors := by
  intro x hx y
  rw [L.match_color]
  have h := (L.in_base ok x).mp hx
  constructor
  · exact fun e => (L.in_base ok _).mpr (e.1.mp h)
  intro hy
  have t := (L.in_base ok _).mp hy
  have q : G.index x.val = G.index y.val := Eq.trans h (Eq.symm t)
  exact ⟨iff_of_true h t,by simp only [positions,q]⟩

abbrev family := Glue.Family.form (L.base ok) L.colors (L.permanent ok)

end Layout
end QIso.Geometry
