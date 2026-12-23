import Quasigroup.OutlinePlace

/-! Extend the local offset on one fixed complement and every source generator by the identity. No enumeration in the ambient symmetric group is needed. -/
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

def copy : α ≃ ↥H'.S :=
  Equiv.ofBijective (fun x => ⟨a.i x,a.mem x⟩)
    ⟨fun _ _ e => a.i.injective (congrArg Subtype.val e),
      fun y => by obtain ⟨x,m⟩ := a.lift y.property; exact ⟨x,Subtype.ext m⟩⟩

def push : Perm α →* Perm δ := Perm.extendDomainHom (p := (· ∈ H'.S)) a.copy

omit [Fintype α] [Fintype δ] [Add V] in
theorem push_here (p : Perm α) (x : α) : a.push p (a.i x) = a.i (p x) :=
  Perm.extendDomain_apply_image p a.copy x

omit [Fintype α] [Fintype δ] [Add V] in
theorem push_out (p : Perm α) (x : δ) (i : x ∉ H'.S) : a.push p x = x :=
  Perm.extendDomain_apply_not_subtype p a.copy i

def rawExtend (e : α ≃ β) : Perm δ :=
  let g := a.copy.symm.trans (e.trans t.copy)
  let h : {x : δ // x ∉ H'.S} ≃ {y : δ // y ∉ K'.S} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr g])
  ((Equiv.sumCompl (· ∈ H'.S)).symm.trans (Equiv.sumCongr g h)).trans
    (Equiv.sumCompl (· ∈ K'.S))

omit [Add V] [Add W] [Fintype α] [Fintype β] in
theorem extend_here (e : α ≃ β) : a.Over t e (a.rawExtend t e) := by
  intro x
  change a.rawExtend t e ((Equiv.sumCompl (· ∈ H'.S)) (.inl (a.copy x))) = _
  simp only [rawExtend,Equiv.trans_apply,symm_apply_apply]
  change t.i (e (a.copy.symm (a.copy x))) = _
  rw [symm_apply_apply]

omit [Add V] [Add W] [Fintype α] [Fintype β] in
theorem covered (e : α ≃ β) : Covers H'.S K'.S (a.rawExtend t e) := by
  intro x
  constructor
  · intro m
    obtain ⟨y,rfl⟩ := a.lift m
    rw [a.extend_here t e y]
    exact t.mem _
  intro m
  obtain ⟨y,u⟩ := t.lift m
  obtain ⟨z,rfl⟩ := e.surjective y
  have q := (a.rawExtend t e).injective ((a.extend_here t e z).trans u)
  exact q ▸ a.mem z

def extend (e : α ≃ β) : Perm δ := pad (a.covered t e)

omit [Add V] [Add W] [Fintype α] [Fintype β] in
theorem over (e : α ≃ β) : a.Over t e (a.extend t e) :=
  fun x => (pad_in (a.covered t e) (a.mem x)).trans (a.extend_here t e x)

end Place

end QIso.Outline

