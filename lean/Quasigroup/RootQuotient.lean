import Quasigroup.SlotMotion
import Quasigroup.DetectorSize

/-! The stabilizer of a root factors out precisely the pure shifts
vanishing on its support. Its extra kernel has the size of the
coordinate slice even when the action on the short list has kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

open Finset Module
variable (S : Slots N p) [DecidableEq I] (R : Finset I)

namespace Slots

def stabilizer : Subgroup G where
  carrier := {g | R.image (S.back g) = R}
  one_mem' := by rw [Set.mem_setOf_eq,S.id,image_id]
  mul_mem' := fun {g h} a b => by
    change R.image (S.back (g*h)) = R
    rw [S.mul,← image_image,show R.image (S.back g) = _ from a]
    exact b
  inv_mem' := fun {g} h => by
    have e := congrArg (fun V : Finset I => V.image (S.back g⁻¹))
      (show R.image (S.back g) = R from h)
    dsimp only at e
    rw [image_image,← S.mul,mul_inv_cancel,S.id,image_id] at e
    exact e.symm

def place (x : Space E) : S.stabilizer R :=
  ⟨N.shift x,show R.image (S.back (N.shift x)) = R by rw [S.fixed,image_id]⟩

theorem place_inj : Function.Injective (S.place R) := fun _ _ h =>
  N.inj (congrArg (fun g : S.stabilizer R => g.val) h)

def hidden : Subgroup (S.stabilizer R) where
  carrier := {g | ∃ x, Gluing.read (ZMod p) E R x = 0 ∧ S.place R x = g}
  one_mem' := ⟨0,map_zero _,Subtype.ext N.zero⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by rw [map_add,hx,hy,add_zero],Subtype.ext (N.add _ _)⟩
  inv_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,by rw [map_neg,hx,neg_zero],Subtype.ext (N.neg _)⟩

instance hidden_normal : (S.hidden R).Normal := by
  constructor
  rintro _ ⟨x,hx,rfl⟩ g
  refine ⟨N.action p g.val x,?_,Subtype.ext (N.conjugate _ _ _)⟩
  funext i
  have e : S.back g.val i.val ∈ R :=
    (show R.image (S.back g.val) ⊆ R from (show R.image (S.back g.val) = R from g.property).le)
      (mem_image_of_mem _ i.property)
  exact S.single g.val x i.val (congrFun hx ⟨_,e⟩)

abbrev Over := (S.stabilizer R) ⧸ S.hidden R
abbrev proj : (S.stabilizer R) →* S.Over R := QuotientGroup.mk' (S.hidden R)
abbrev base : S.Over R →* B :=
  QuotientGroup.lift (S.hidden R) (π.comp (S.stabilizer R).subtype) (by
    rintro _ ⟨x,_,rfl⟩
    exact MonoidHom.mem_ker.mpr (N.projected x))

def send (x : Space E) : (S.base R).ker :=
  ⟨S.proj R (S.place R x),MonoidHom.mem_ker.mpr (N.projected x)⟩

theorem send_onto : Function.Surjective (S.send R) := by
  rintro ⟨y,h⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (S.hidden R) y
  obtain ⟨x,hx⟩ := (N.range g.val).mp (MonoidHom.mem_ker.mp h)
  exact ⟨x,Subtype.ext (congrArg (S.proj R) (show S.place R x = g from Subtype.ext hx))⟩

theorem send_eq (x y : Space E) :
    S.send R x = S.send R y ↔ Gluing.read (ZMod p) E R x = Gluing.read (ZMod p) E R y := by
  rw [Subtype.ext_iff]
  change S.proj R (S.place R x) = S.proj R (S.place R y) ↔ _
  rw [eq_comm,← inv_mul_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,
    show (S.proj R).ker = S.hidden R from QuotientGroup.ker_mk' _]
  have e : (S.place R y)⁻¹ * S.place R x = S.place R (x-y) := by
    apply Subtype.ext
    change (N.shift y)⁻¹ * N.shift x = N.shift (x-y)
    rw [sub_eq_neg_add,N.add,N.neg]
  rw [e,← sub_eq_zero,← map_sub]
  constructor
  · rintro ⟨z,h,hz⟩
    exact S.place_inj R hz ▸ h
  intro h
  exact ⟨_,h,rfl⟩

def lift (y : Slice E R) := (read_surj (k := ZMod p) R y).choose

omit [DecidableEq I] in
theorem read_lift (y : Slice E R) : Gluing.read (ZMod p) E R (lift (p := p) R y) = y :=
  (read_surj (k := ZMod p) R y).choose_spec

def parameter : Slice E R ≃ (S.base R).ker := by
  apply Equiv.ofBijective (fun y => S.send R (lift (p := p) R y))
  constructor
  · intro a b e
    simpa only [read_lift] using (S.send_eq R _ _).mp e
  intro y
  obtain ⟨x,rfl⟩ := S.send_onto R y
  exact ⟨_,(S.send_eq R _ _).mpr (read_lift R (Gluing.read (ZMod p) E R x))⟩

theorem extra [∀ i, Finite (E i)] :
    Nat.card (S.base R).ker = (Gluing.root (ZMod p) E R).ncard := by
  rw [root_size]
  exact Nat.card_congr (S.parameter R).symm

end Slots
end QIso.Glue.Active
