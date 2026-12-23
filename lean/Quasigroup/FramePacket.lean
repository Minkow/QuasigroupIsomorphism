import Quasigroup.MarkCount

/-! Input letters may only use original directions. The output of a
two-letter sum has a larger allowable set of directions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective
open Geometry Geometry.Rank Finset
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {d : X} {S T : Finset X}

namespace Frame

def support (B : Frame X) : B.Label → Finset X
  | none => ∅
  | some ⟨d,_⟩ => {d}

theorem small (B : Frame X) (l : B.Label) : (B.support l).card ≤ 1 := by
  rcases l with _|⟨d,m⟩ <;> simp [support]

theorem supported (B : Frame X) (l : B.Label) (S : Finset X) :
    B.support l ⊆ S ↔ B.In S l := by
  rcases l with _|⟨d,m⟩ <;> simp [support,In]

theorem null (B : Frame X) (l : B.Label) :
    B.N.r (B.support l) = 0 ↔ l = none := by
  rcases l with _|⟨d,m⟩
  · simp [support]
  exact iff_of_false (fun h => B.live d (by rw [Has,empty]; exact h)) (by simp)

abbrev Packet (B : Frame X) (S : Finset X) := {l : B.Label // B.In S l}

def expansion (B : Frame X) (S : Finset X) :
    Option (Σ d : ↥S, B.Mark d.val) ≃ B.Packet S where
  toFun
    | none => ⟨none,trivial⟩
    | some ⟨d,m⟩ => ⟨some ⟨d.val,m⟩,d.property⟩
  invFun
    | ⟨none,_⟩ => none
    | ⟨some ⟨d,m⟩,h⟩ => some ⟨⟨d,h⟩,m⟩
  left_inv := by rintro (_|⟨⟨d,h⟩,m⟩) <;> rfl
  right_inv := by rintro ⟨_|⟨d,m⟩,h⟩ <;> rfl

variable [Fintype X]

theorem packet_count (B : Frame X) (h : ∀ d ∈ S, ∃ F : Patch B, d ∈ F.area) :
    Fintype.card (B.Packet S) = 1 + (B.q - 1) * S.card := by
  have e (d : ↥S) : Fintype.card (B.Mark d.val) = B.q - 1 := by
    obtain ⟨F,hd⟩ := h d.val d.property
    rw [F.mark_count hd,F.order]
  rw [← Fintype.card_congr (B.expansion S),Fintype.card_option,Fintype.card_sigma]
  simp [e,add_comm,mul_comm]

end Frame

structure World (B : Frame X) where
  O : Finset X
  fixed : B.fixed ⊆ O
  patches : ∀ S ⊆ O, S.card ≤ 6 → ∃ F : Patch B, S ⊆ F.area

namespace World

@[ext] structure Letter (W : World B) where
  val : B.Label
  inside : B.In W.O val

variable {W : World B}

instance : DecidableEq W.Letter := Classical.typeDecidableEq _
instance : Zero W.Letter := ⟨⟨none,trivial⟩⟩

def unpack (W : World B) : W.Letter ≃ B.Packet W.O where
  toFun v := ⟨v.val,v.inside⟩
  invFun l := ⟨l.val,l.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem covers (W : World B) (d : X) (h : d ∈ W.O) : ∃ F : Patch B, d ∈ F.area := by
  obtain ⟨F,e⟩ := W.patches {d} (singleton_subset_iff.mpr h) (by simp)
  exact ⟨F,singleton_subset_iff.mp e⟩

theorem Letter.present (a : W.Letter) : ∃ F : Patch B, B.In F.area a.val := by
  obtain ⟨F,h⟩ := W.patches (B.support a.val) ((B.supported _ _).mpr a.inside)
    ((B.small _).trans (by decide))
  exact ⟨F,(B.supported _ _).mp h⟩

theorem has_patch (W : World B) : Nonempty (Patch B) :=
  ⟨(W.covers _ (W.fixed B.first)).choose⟩

variable [Fintype X]
instance : Fintype W.Letter := Fintype.ofEquiv _ W.unpack.symm

theorem letters (W : World B) :
    Fintype.card W.Letter = 1 + (B.q - 1) * W.O.card :=
  (Fintype.card_congr W.unpack).trans (B.packet_count W.covers)

theorem order (W : World B) : 1 < B.q := by
  obtain ⟨F⟩ := W.has_patch
  rw [← F.order]
  exact Fintype.one_lt_card

theorem prime_exists (W : World B) : ∃ p : ℕ, p.Prime ∧ p ∣ B.q :=
  Nat.exists_prime_and_dvd W.order.ne'

end World
end QIso.Projective
