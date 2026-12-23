import Quasigroup.CyclicFieldMinimum
import Quasigroup.FlagFactors

/-! A smallest nonzero cyclic space is simple, and it comes with a distinguished generator. Its restricted action is inherited from the actual ambient action. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

open Gluing

def primary (x : X) : AddSubgroup X := (closed S x).additive S
def point (x : X) : primary S x := ⟨x,self S x⟩

theorem point_ne (m : Minimal S x) : point S x ≠ 0 :=
  fun e => m.1 (congrArg Subtype.val e)

variable (gen : groupOf S = ⊤)

def move (gen : groupOf S = ⊤) (x : X) : DistribMulAction G (primary S x) :=
  Tensor.Section.subAction (D := primary S x)
    (fun g => (closed S x).act g (by rw [gen]; trivial))

include gen in
theorem spans (m : Minimal S x) :
    letI := move S gen x
    Simple G (primary S x) := by
  classical
  letI := move S gen x
  intro y ny T law mem z
  let U := T.map (primary S x).subtype
  let L := Finset.univ.filter fun a => a ∈ U
  have elt (a : X) : a ∈ L ↔ a ∈ U := by simp [L]
  have c : Closed S L := by
    refine ⟨(elt _).mpr U.zero_mem,fun a h b k =>
      (elt _).mpr (U.sub_mem ((elt a).mp h) ((elt b).mp k)),?_⟩
    intro g _ a h
    obtain ⟨b,u,rfl⟩ := (elt _).mp h
    exact (elt _).mpr ⟨g • b,law g b u,rfl⟩
  have hit : y.val ∈ L := (elt _).mpr ⟨y,mem,rfl⟩
  have sub := smallest S c hit
  rw [same S m y.property (fun e => ny (Subtype.ext e))] at sub
  obtain ⟨b,h,e⟩ := (elt z.val).mp (sub z.property)
  exact (show b = z from Subtype.ext e) ▸ h
end QIso.CyclicField

