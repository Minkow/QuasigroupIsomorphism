import Quasigroup.FlagFrameDivide

/-! Merge two consecutive locked pieces by trying one shear. Requiring identity on the combined quotient preserves the old boundary, even though it has disappeared from the list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}
namespace Atlas
variable (F : Atlas A)
variable [Fintype I]
variable {t : ℝ} {i : I}
variable {S : F.stabilizer → Prop}

open Slice

theorem combine {l r : Row (A i)} {D E : Slice (A i)}
    (src : (F i).entries = l ++ [⟨D,false⟩,⟨E,false⟩] ++ r)
    (tiny : D.mass.val+E.mass.val ≤ 2*τ) : F.Divide τ S := by
  have v := (F i).valid
  rw [src,List.append_assoc] at v
  have left : Chain ⊥ l D.lo := v.chop.1
  have right : Chain E.hi r ⊤ := v.chop.2.2
  have h : D.hi = E.lo := v.chop.2.1
  let M : Row (A i) := [⟨D.merge E h,false⟩]
  have valid : Chain ⊥ (l++M++r) ⊤ :=
    (left.append (show Chain D.lo M E.hi from ⟨rfl,rfl⟩)).append right
  have b : FlagBudget.Rule τ (row [⟨D,false⟩,⟨E,false⟩]) (row M)
      (D.mass.val*E.mass.val) := by
    change FlagBudget.Rule τ [.locked D.mass,.locked E.mass] [.locked (D.merge E h).mass] _
    rw [D.mass_merge]
    exact .combine _ _ tiny
  have m (f : AddAut (A i).V) : accepts [⟨D,false⟩,⟨E,false⟩] f ↔ D.Quiet f ∧ E.Quiet f := by
    rw [accepts_pair,fixed_iff,fixed_iff]
  obtain ⟨H,u,z,k⟩ := F.edit src valid b (by
    intro g a
    obtain ⟨p,q,_⟩ := (merge_quiet_iff h).mp (fixed_iff.mp (accepts_single.mp a))
    exact (m _).mpr ⟨p,q⟩)
  let shift : (E.axis.V →+ D.axis.V) → F.stabilizer := fun a => by
    refine ⟨Pi.mulSingle i (shear h a),(F.member _).mpr ?_⟩
    intro j
    by_cases e : j = i
    · subst j
      rw [Pi.mulSingle_eq_same,src,accepts_append,accepts_append,m]
      exact ⟨⟨fun _ s => allows_of_quiet (shear_remote h a _ (Or.inl (left.bounds s).2)),
        shear_left h a,shear_right h a⟩,
        fun _ s => allows_of_quiet (shear_remote h a _ (Or.inr (right.bounds s).1))⟩
    rw [Pi.mulSingle_eq_of_ne e]
    exact fun _ _ => allows_of_quiet (quiet_one _)
  letI : Finite (E.axis.V →+ D.axis.V) := Finite.of_injective
    (fun f : E.axis.V →+ D.axis.V => (f : E.axis.V → D.axis.V)) DFunLike.coe_injective
  letI := Fintype.ofFinite (E.axis.V →+ D.axis.V)
  refine ⟨H,_,univ.image shift,u,z,fun _ => (logCount_mono card_image_le).trans ?_,?_⟩
  · rw [card_univ,← Nat.card_eq_fintype_card]
    exact D.merge_count E
  intro g _
  have q := (F.member g.val).mp g.property i
  rw [src,accepts_append,accepts_append,m] at q
  let a := cross D E (g.val i)
  refine ⟨_,mem_image_of_mem shift (mem_univ a),(k _).mpr (accepts_single.mpr
    (fixed_iff.mpr ?_))⟩
  change (D.merge E h).Quiet (((shift a).val i)⁻¹ * g.val i)
  rw [show (shift a).val i = shear h a by simp only [shift,Pi.mulSingle_eq_same]]
  exact (merge_exact h a).mpr ⟨q.1.2.1,q.1.2.2,rfl⟩

end Atlas

end QIso.FlagFrame

