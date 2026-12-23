import Quasigroup.OutlineDomain
import Quasigroup.OutlineGroup

/-! Retain all linear witnesses to the homogeneous comparison. Each point motion has at least one witness, which need not be unique. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
variable [Add V] [Add W] [Add Y] {A : Profile P V} {B : Profile Q W} {C : Profile R Y}
  {d : A.Names ≃ B.Names} {g : V ≃+ W}
variable {e : α ≃ β} {b : A.Root ≃ B.Root}
variable {D : Gate A.Root B.Root}
open Follow
variable {δ : Type u} [Fintype δ] {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
  {f r : Perm δ}
namespace Place
variable (a : Place A H H') (t : Place B K K') (o : Sheet H K)
open Carry Factors
variable {v : Sheet H' K'} (y : Hit v) {n k : ℕ}

def paired : Subgroup (y.group × AddAut V) where
  carrier := {x | Actual A A (a.domain y x.1) x.2}
  one_mem' := by
    change Actual A A (a.domain y 1) (1 : AddAut V)
    rw [map_one]
    exact Actual.identity A
  mul_mem' := by
    intro p q r u
    change Actual A A (a.domain y (p.1*q.1)) (p.2*q.2)
    rw [map_mul]
    exact Actual.trans u r
  inv_mem' := by
    intro p r
    change Actual A A (a.domain y p.1⁻¹) (p.2⁻¹)
    rw [map_inv]
    exact Actual.symm r

def Proved (v : Sheet H' K') :=
  ∀ f ∈ v.data.read.accepts, ∃ (e : α ≃ β) (g : V ≃+ W), Actual A B e g ∧ a.Over t e f

omit [Fintype α] [Fintype β] [Fintype δ] in
theorem witnesses (h : a.Proved t v) (p : y.group) : ∃ g : AddAut V, (p,g) ∈ a.paired y := by
  obtain ⟨e,g,m,u⟩ := h _ y.base
  obtain ⟨l,r,s,w⟩ := h _ (y.allows p.property)
  have same : l.trans e.symm = a.domain y p := by
    ext x
    apply e.injective
    rw [trans_apply,apply_symm_apply]
    apply t.i.injective
    rw [← u,a.intern,← w]
    rfl
  refine ⟨r.trans g.symm,?_⟩
  change Actual A A (a.domain y p) (r.trans g.symm)
  rw [← same]
  exact s.trans m.symm

def witness (h : a.Proved t v) : Carry.Cover y.group (AddAut V) :=
  ⟨a.paired y,a.witnesses t y h⟩

omit [Fintype β] [Fintype δ] in
theorem names_fixed (h : a.Proved t v) {p : y.group}
    (w : p ∈ (a.witness t y h).silent) (x : α) : A.name (a.domain y p x) = A.name x := by
  have m : Actual A A (a.domain y p) (1 : AddAut V) := w
  exact m.passes.rigid (fun _ => rfl) (A.name x)

end Place

end QIso.Outline

