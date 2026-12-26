import Supplement.AlternatingGroup.Outer
import Supplement.Primitive.Degree

/-!
# The local group for an alternating factor

Away from degree six an automorphism yields a unique permutation
of the letters. In degree six the two possible classes of elements
of order three cost at most one extra bit.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open AltAction
variable {I : Type u} [Fintype I] [DecidableEq I]
  {a b : Perm I} {e d : MulAut (alternatingGroup I)}

theorem via_faithful (p : Via a e) (q : Via a d) : e = d :=
  MulEquiv.ext fun x => Subtype.ext ((p x).trans (q x).symm)

theorem via_unique (h : 5 ≤ Fintype.card I) (p : Via a e) (q : Via b e) : a = b := by
  suffices t : a⁻¹ = b⁻¹ from inv_injective t
  apply Equiv.ext
  intro x
  by_contra ne
  let i := a⁻¹ x
  let j := b⁻¹ x
  have l : 1 < (rest i j).card := by rw [rest_card ne]; omega
  obtain ⟨y,hy,z,hz,yz⟩ := Finset.one_lt_card.mp l
  obtain ⟨yi,yj⟩ := mem_rest.mp hy
  obtain ⟨zi,zj⟩ := mem_rest.mp hz
  let t : rest i y := ⟨z,mem_rest.mpr ⟨zi,yz.symm⟩⟩
  have s := DFunLike.congr_fun ((p (spoke yi.symm t)).symm.trans (q (spoke yi.symm t))) x
  change a ((spoke yi.symm t).val i) = b ((spoke yi.symm t).val j) at s
  rw [first,fixed yi.symm t (Ne.symm ne) yj.symm zj.symm,show b j = a i by simp [i,j]] at s
  exact yi (a.injective s)

theorem letter_map (h : 5 ≤ Fintype.card I) (v : Fintype.card I ≠ 6) :
    ∃ p : MulAut (alternatingGroup I) →* Perm I, Function.Injective p := by
  have t (c : MulAut (alternatingGroup I)) : ∃ a : Perm I, Via a c :=
    from_cycles h (fun _ m => image_three h m ((alternatives h c m).resolve_right
      (fun b => v b.1)) m)
  choose f w using t
  let p : MulAut (alternatingGroup I) →* Perm I := {
    toFun := f
    map_one' := via_unique h (w 1) (by intro a; simp)
    map_mul' a b := via_unique h (w (a*b)) ((w a).mul (w b))
  }
  exact ⟨p,fun a b e => via_faithful (w a) ((show f a = f b from e).symm ▸ w b)⟩

theorem two_classes (h : 5 ≤ Fintype.card I) {x : alternatingGroup I}
    (hx : x.val.IsThreeCycle) :
    ∃ z : Bool → MulAut (alternatingGroup I), ∀ e : MulAut (alternatingGroup I),
      ∃ b : Bool, Preserves x ((z b)⁻¹*e) := by
  by_cases p : ∀ e, Preserves x e
  · exact ⟨fun _ => 1,fun e => ⟨true,p _⟩⟩
  obtain ⟨d,m⟩ := not_forall.mp p
  have q := ((alternatives h d hx).resolve_left m).2
  refine ⟨fun b => if b then d else 1,fun e => ?_⟩
  rcases alternatives h e hx with t|t
  · exact ⟨false,by simpa [Preserves] using t⟩
  have u := transport d⁻¹ (repeated (by decide : 2 ≤ 2) q t.2)
  rw [MulAut.inv_apply_self] at u
  exact ⟨true,u⟩

theorem aut_alt (h : 5 ≤ Fintype.card I) :
    Nat.card (MulAut (alternatingGroup I)) ≤ 2 * (Fintype.card I).factorial := by
  obtain ⟨a,b,ab⟩ := edge h
  obtain ⟨i⟩ := third ab h
  obtain ⟨z,t⟩ := two_classes h (three ab i)
  choose c l using t
  have p (e : MulAut (alternatingGroup I)) : ∃ r : Perm I, Via r ((z (c e))⁻¹ * e) :=
    from_cycles h (fun _ m => image_three h (three ab i) (l e) m)
  choose f w using p
  have s : Function.Injective (fun e => (c e,f e)) := by
    intro a b k
    obtain ⟨u,v⟩ := Prod.mk.inj k
    have m := w a
    rw [u,v] at m
    exact mul_left_cancel (via_faithful m (w b))
  have v := Nat.card_le_card_of_injective _ s
  rwa [Nat.card_prod,Nat.card_perm,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_eq_fintype_card (α := I)] at v

end QIso.Supplement.Primitive
