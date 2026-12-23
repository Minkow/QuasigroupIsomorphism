import Quasigroup.OutlinePad
import Quasigroup.OutlineRead

/-! Recover the entire normalized coset by composing its representative and applying the same homomorphism to all generators. -/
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
variable (inc : H.S ⊆ H'.S) (tag : Ink δ) (w : Request H'.S)

omit [Fintype α] [Fintype β] [Add V] [Add W] in
theorem splice (e : α ≃ β) (p : Perm α) (f : Perm δ) :
    a.extend t e * a.push p = f ↔
      a.Over t (p.trans e) f ∧ ∀ x ∉ H'.S, f x = anchor H'.S K'.S x := by
  constructor
  · rintro rfl
    constructor
    · intro x
      rw [Perm.mul_apply,a.push_here,a.over t e]
      rfl
    intro x i
    rw [Perm.mul_apply,a.push_out p x i]
    exact pad_out _ i
  rintro ⟨m,v⟩
  ext x
  by_cases i : x ∈ H'.S
  · obtain ⟨y,rfl⟩ := a.lift i
    rw [Perm.mul_apply,a.push_here,a.over t e,m]
    rfl
  rw [Perm.mul_apply,a.push_out p x i,v x i]
  exact pad_out _ i

variable [Finite V] {k l : ℕ} {small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x}
  {limit : Fintype.card α ≤ 2^l}

def project (r : a.Trace t o tag w small limit) :=
  r.answer.send a.push (a.extend t r.p.origin)

theorem project_ok (h : a.Enforces t w) (r : a.Trace t o tag w small limit) :
    (a.project t o tag w r).Correct (· ∈ (clipped H'.S K'.S
      (o.advance H' K' inc tag w).rule).accepts) := by
  have ok : r.answer.Correct (fun p => a.tableOK t o tag w (p.trans r.p.origin)) :=
    fun p => r.correct p
  apply ok.send
  intro f
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨e,d,z⟩ := (a.read t o inc tag w h f).mp u
    let p := e.trans r.p.origin.symm
    have eq : p.trans r.p.origin = e := by ext; simp [p]
    exact ⟨p,(a.splice _ _ _ f).mpr ⟨eq.symm ▸ z,fun x i => v ⟨x,i⟩⟩,eq.symm ▸ d⟩
  rintro ⟨p,s,d⟩
  obtain ⟨v,z⟩ := (a.splice _ _ _ f).mp s
  exact ⟨(a.read t o inc tag w h f).mpr ⟨_,d,v⟩,fun x => z _ x.property⟩

end Place

end QIso.Outline

