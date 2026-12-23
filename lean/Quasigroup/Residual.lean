import Quasigroup.DetectedInvariant

/-! Work in an actual submodule of the quotient. A test on arbitrary
representatives in W suffices for the vanishing of the third
difference operator on W/R. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Module
universe u v w r s
variable {k : Type u} [Field k] {D : Type v} [AddCommGroup D] [Module k D]
    (W R : Submodule k D)

def part := W.map R.mkQ

def cls (x : D) (hx : x ∈ W) : part W R := ⟨R.mkQ x,x,hx,rfl⟩

theorem representative (y : part W R) : ∃ x : D, ∃ hx : x ∈ W, cls W R x hx = y := by
  obtain ⟨x,hx,e⟩ := y.property
  exact ⟨x,hx,Subtype.ext e⟩

theorem equal_cls {x y : D} {hx : x ∈ W} {hy : y ∈ W} :
    cls W R x hx = cls W R y hy ↔ R.mkQ x = R.mkQ y := Subtype.ext_iff

theorem cls_zero {x : D} {hx : x ∈ W} : cls W R x hx = 0 ↔ R.mkQ x = 0 :=
  Subtype.ext_iff

structure Preserves (f : End k D) : Prop where
  big : ∀ x ∈ W, f x ∈ W
  small : ∀ x ∈ R, f x ∈ R

namespace Preserves
variable {W R} {f g h : End k D} (a : Preserves W R f) (b : Preserves W R g)
    (c : Preserves W R h)

def down : End k (part W R) := (R.mapQ R f (fun _ hx => a.small _ hx)).restrict (by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨f x,a.big _ hx,rfl⟩)

theorem apply (x : D) (hx : x ∈ W) :
    a.down (cls W R x hx) = cls W R (f x) (a.big _ hx) := rfl

theorem sub (x : D) (hx : x ∈ W) :
    (a.down - LinearMap.id : End k (part W R)) (cls W R x hx) =
      cls W R (f x-x) (W.sub_mem (a.big _ hx) hx) := by
  apply Subtype.ext
  exact (map_sub R.mkQ (f x) x).symm

theorem third (test : ∀ x ∈ W, R.mkQ
    (((f-LinearMap.id).comp ((g-LinearMap.id).comp (h-LinearMap.id))) x) = 0) :
    (a.down-LinearMap.id).comp ((b.down-LinearMap.id).comp (c.down-LinearMap.id)) = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,hx,rfl⟩ := representative W R y
  rw [LinearMap.comp_apply,LinearMap.comp_apply,c.sub,b.sub,a.sub,LinearMap.zero_apply,cls_zero]
  exact test x hx

theorem comp {l : End k D} (d : Preserves W R l) (e : l = f.comp g) :
    d.down = a.down.comp b.down := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,hx,rfl⟩ := representative W R y
  rw [LinearMap.comp_apply,b.apply,a.apply,d.apply,equal_cls,e,LinearMap.comp_apply]

theorem id (e : f = LinearMap.id) : a.down = LinearMap.id := by
  apply LinearMap.ext
  intro y
  obtain ⟨x,hx,rfl⟩ := representative W R y
  rw [a.apply,LinearMap.id_apply,equal_cls,e,LinearMap.id_apply]

end Preserves

variable {I : Type w} {J : Type r} {E : I → Type s} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] {Y : J → Type v} [∀ j, AddCommGroup (Y j)] [∀ j, Module k (Y j)]
    {T : Space E →ₗ[k] Space Y} {a : ℕ}

abbrev clean (T : Space E →ₗ[k] Space Y) (a : ℕ) := (Z T a).dualCoannihilator
abbrev residual (T : Space E →ₗ[k] Space Y) (a : ℕ) := part (clean T a) (LinearMap.range T)

theorem contained : LinearMap.range T ≤ clean T a := by
  rintro _ ⟨x,rfl⟩
  apply (Submodule.mem_dualCoannihilator _).mpr
  intro l hl
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp (Z_sub T a hl)) x

theorem Motion.restrict [DecidableEq I] [DecidableEq J] {p : I → I} {q : J → J}
    {f : End k (Space E)} {g : End k (Space Y)} (m : Motion T f g p q) (a : ℕ) :
    Preserves (clean T a) (LinearMap.range T) g :=
  ⟨fun _ => m.annihilator,fun _ => m.preserves_image⟩

end QIso.Gluing
