import Supplement.Alternating.SingleLetter

/-!
# A nonzero difference supported on two letters
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Finset
universe v
variable {G I D V : Type v} [Group G] [Fintype I] [Field D] [AddCommGroup V]
  {σ : G →* Perm I} {ρ : G →* AddAut V}

structure Edge (σ : G →* Perm I) (ρ : G →* AddAut V) where
  F : Finset I
  a : I
  b : I
  v : V
  g : G
  size : F.card < 7
  left : a ∉ F
  right : b ∉ F
  diff : a ≠ b
  start : Supported σ ρ v (insert a F)
  fixed : ∀ i ∈ F, σ g i = i
  hit : σ g a = b
  changed : ρ g v ≠ v
  pair : Supported σ ρ (ρ g v - v) {a,b}

namespace Block
variable {B : Block σ D}

theorem Apart.edge [Module D V] (s : B.Apart ρ) (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (q : Moving.Quasi G) (faith : Function.Injective ρ) (d : Dense ρ D) :
    Nonempty (Edge σ ρ) := by
  have inj := s.injective h large q faith d
  obtain ⟨w,nw⟩ := B.moves faith 1
  let v := ρ (B.elt 1) w - w
  have m : Supported σ ρ v (B.letters 1) := by
    intro a f
    have sub : (σ a).support ⊆ (B.letters 1)ᶜ := fun i hi =>
      mem_compl.mpr fun j => Perm.mem_support.mp hi (f i j)
    have t := B.local_of_support h large inj (by rw [card_compl,B.card]; omega) sub
    exact s.local_action t (disjoint_compl_left) w
  have mv : ∃ a, ρ a v ≠ v := by
    by_contra! t
    exact nw (Deletion.no_fixed d (Deletion.moves q faith) v t)
  obtain ⟨F,i,g,n,x,y,ne,fixed,act,changed⟩ := m.single mv
  rw [B.card] at n
  refine ⟨⟨F,i,σ g i,v,g,n,x,y,ne,fixed,act,rfl,changed,?_⟩⟩
  intro u hu
  have sub : (σ u).support ⊆ ({i,σ g i} : Finset I)ᶜ := fun j r =>
    mem_compl.mpr fun t => Perm.mem_support.mp r (hu j t)
  have count : ({i,σ g i} : Finset I).card = 2 := card_eq_two.mpr ⟨_,_,ne,rfl⟩
  have lu := B.local_of_support h large inj (by rw [card_compl,count]; omega) sub
  apply fixes_closure (K := B.gens _) _ lu
  rintro _ ⟨a,small,rfl⟩
  have off := Finset.disjoint_right.mp (subset_compl_iff_disjoint_right.mp small)
  have room : (F ∪ B.letters a).card ≤ 20 := by
    have z := card_union_le F (B.letters a)
    rw [B.card] at z
    omega
  obtain ⟨t,e,l⟩ := h.send large room
    (notMem_union.mpr ⟨x,off (a := i) (by simp)⟩)
    (notMem_union.mpr ⟨y,off (a := σ g i) (by simp)⟩)
  have same : ρ g v = ρ t v := by
    apply fixed.agree
    intro j r
    rcases mem_insert.mp r with rfl|m
    · exact e.symm
    exact (act _ m).trans (l _ (mem_union_left _ m)).symm
  have loc : (σ t).support ⊆ (B.letters a)ᶜ := fun j r =>
    mem_compl.mpr fun b => Perm.mem_support.mp r (l j (mem_union_right _ b))
  have ht := B.local_of_support h large inj (by rw [card_compl,B.card]; omega) loc
  rw [same]
  exact s.reverse_action ht disjoint_compl_left v

end Block
end QIso.Supplement.Alternating
