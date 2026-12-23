import Quasigroup.OverlapAdd
import Quasigroup.FiniteCoordinates

/-! Counting marked points identifies the field order and hence its
characteristic on every patch, with no choice of field isomorphisms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective
open Geometry Geometry.Rank Finset
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {d : X}

namespace Patch

theorem minus_one (K : Type*) [Field K] [Fintype K] :
    Fintype.card {k : K // k ≠ 0} = Fintype.card K - 1 := by
  rw [Fintype.card_subtype_compl (fun k : K => k = 0)]
  simp

theorem scalar_mark (F : Patch B) (hd : d ∈ F.area) (k : {k : F.K // k ≠ 0}) :
    ∃ m : B.Mark d, F.Placed (some ⟨d,m⟩) (k.val • F.f d) := by
  have h := F.encode_placed (k.val • F.f d)
  obtain ⟨m,e⟩ := h.direction ((F.given hd).scale k.property)
  exact ⟨m,e ▸ h⟩

variable [Fintype X]

theorem mark_count (F : Patch B) (hd : d ∈ F.area) :
    Fintype.card (B.Mark d) = Fintype.card F.K - 1 := by
  choose f hf using F.scalar_mark hd
  have inj : Function.Injective f := by
    intro k l e
    have h := hf k
    rw [e] at h
    exact Subtype.ext (smul_left_injective F.K (F.nz d hd) (h.unique (hf l)))
  have surj : Function.Surjective f := by
    intro m
    have h := F.eval_placed (l := some ⟨d,m⟩) hd
    obtain ⟨k,n,e⟩ := h.1.factor
    refine ⟨⟨k,n⟩,?_⟩
    have g := hf ⟨k,n⟩
    simp only at g
    rw [e] at g
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj (g.same_label h))).2
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm.trans (minus_one _)

end Patch

variable [Fintype X]

def Frame.q (B : Frame X) := Fintype.card (B.Mark B.b) + 1

theorem Patch.order (F : Patch B) : Fintype.card F.K = B.q := by
  rw [Frame.q,F.mark_count (F.frame B.second),Nat.sub_add_cancel]
  exact le_of_lt Fintype.one_lt_card

theorem Patch.characteristic (F : Patch B) {p : ℕ} (hp : p.Prime) (dvd : p ∣ B.q) :
    CharP F.K p := by
  obtain ⟨l,ch,r,hl,e⟩ := FiniteField.card' F.K
  rw [← F.order,e] at dvd
  rwa [(Nat.prime_dvd_prime_iff_eq hp hl).mp (hp.dvd_of_dvd_pow dvd)]

theorem Patch.add_digits (F : Patch B) {p : ℕ} (hp : p.Prime) (dvd : p ∣ B.q)
    (a b : ZMod p) (x : F.V) : a.val • x + b.val • x = (a+b).val • x := by
  letI : CharP F.K p := F.characteristic hp dvd
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [← Nat.cast_smul_eq_nsmul F.K (a+b).val,← Nat.cast_smul_eq_nsmul F.K a.val,
    ← Nat.cast_smul_eq_nsmul F.K b.val]
  simp only [ZMod.natCast_val,ZMod.cast_add (dvd_refl p),add_smul]

end QIso.Projective
