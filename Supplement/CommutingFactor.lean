import Supplement.CommutingProduct

/-!
# A commuting factor of a central simple algebra is central simple

A simple module for one factor generates a nonzero module for the
whole algebra. Its annihilator in the factor kills this larger module,
so it is zero. No assertion about a radical over an extension field
is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix
open Module
universe v w
variable {K : Type w} [Field K] {D : Type v} [Ring D] [Algebra K D]
  {B C : Subalgebra K D}

def Commutes (B : Subalgebra K D) (x : D) := ∀ b ∈ B, b*x = x*b

structure Factor (B C : Subalgebra K D) : Prop where
  le : B ≤ C
  generates : C ≤ Algebra.adjoin K ((B : Set D) ∪ {x | Commutes B x})

theorem Factor.induction (h : Factor B C) {P : D → Prop}
    (left : ∀ x ∈ B, P x) (right : ∀ x, Commutes B x → P x)
    (add : ∀ x y, P x → P y → P (x+y)) (mul : ∀ x y, P x → P y → P (x*y))
    {x : D} (m : x ∈ C) : P x := by
  have e := h.generates m
  clear m
  induction e using Algebra.adjoin_induction with
  | mem a ha => exact ha.elim (left a) (right a)
  | algebraMap c => exact left _ (B.algebraMap_mem c)
  | add x y _ _ a b => exact add _ _ a b
  | mul x y _ _ a b => exact mul _ _ a b

theorem Factor.central (h : Factor B C) (z : Central K C) : Central K B := by
  intro a t
  have comm (x : D) (m : x ∈ C) : x * a.val = a.val * x := by
    apply h.induction (P := fun b => b*a.val = a.val*b) _ _ _ _ m
    · exact fun b hb => congrArg Subtype.val (t ⟨b,hb⟩)
    · exact fun b hb => (hb _ a.property).symm
    · intro b c u v
      rw [add_mul,mul_add,u,v]
    intro b c u v
    rw [mul_assoc,v,←mul_assoc,u,mul_assoc]
  obtain ⟨k,e⟩ := z ⟨a.val,h.le a.property⟩ (fun b => Subtype.ext (comm b.val b.property))
  exact ⟨k,Subtype.ext (congrArg (fun x : C => x.val) e)⟩

def killed (S : Submodule B D) (a : B) := ∀ x ∈ S, a.val * x = 0

def common (S : Submodule B D) : Submodule B D where
  carrier := {x | ∀ a : B, killed S a → a.val * x = 0}
  zero_mem' _ _ := mul_zero _
  add_mem' {x y} hx hy a h := by rw [mul_add,hx a h,hy a h,add_zero]
  smul_mem' b x hx a h := by
    change a.val * (b.val*x) = 0
    rw [←mul_assoc]
    apply hx (a*b)
    intro y hy
    exact (mul_assoc a.val b.val y).trans (h _ (S.smul_mem b hy))

theorem Factor.stable (h : Factor B C) (S : Submodule B D)
    (a : D) (ha : a ∈ C) : ∀ x ∈ common S, a*x ∈ common S := by
  apply h.induction (P := fun b => ∀ x ∈ common S, b*x ∈ common S) _ _ _ _ ha
  · exact fun b hb _ hx => (common S).smul_mem (⟨b,hb⟩ : B) hx
  · intro b hb x hx r k
    rw [←mul_assoc,hb _ r.property,mul_assoc,hx r k,mul_zero]
  · intro b c u v x hx
    rw [add_mul]
    exact (common S).add_mem (u x hx) (v x hx)
  intro b c u v x hx
  rw [mul_assoc]
  exact u _ (v _ hx)

theorem Factor.simple [Nontrivial D] [Finite D] (h : Factor B C) (s : Simple C) : Simple B := by
  obtain ⟨S,m⟩ := IsAtomic.exists_atom (Submodule B D)
  letI : IsSimpleModule B S := isSimpleModule_iff_isAtom.mpr m
  let U : Submodule C D := {
    toAddSubmonoid := (common S).toAddSubmonoid
    smul_mem' b x := h.stable S b.val b.property x }
  haveI : Nontrivial U := by
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.ne_bot
    have e : x ∈ U := fun a k => k x hx
    exact ⟨⟨x,e⟩,0,fun p => nx (congrArg Subtype.val p)⟩
  apply simple_of_copy (V := S)
  intro a t
  have k : killed S a := fun x hx => congrArg Subtype.val (t ⟨x,hx⟩)
  have eq := s.faithful U ⟨a.val,h.le a.property⟩
    (fun x => Subtype.ext ((show x.val ∈ common S from x.property) a k))
  exact Subtype.ext (congrArg (fun x : C => x.val) eq)

end QIso.Supplement.Matrix
