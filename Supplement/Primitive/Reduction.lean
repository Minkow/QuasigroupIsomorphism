import Supplement.Primitive.Component
import Supplement.Primitive.Input
import Supplement.Primitive.Alternating
import Supplement.Primitive.Diagonal

/-!
# Reducing the primitive alternative to an almost simple order estimate

This direction does not use two-generation or Schreier's conjecture.
It gives the literal primitive bound consumed by the frozen library.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal]
variable {q : M →* T} {x : X}
namespace Rows
variable (D : Rows q x)

include D in
theorem other [Nontrivial X] [Finite G] [IsSimpleGroup T] [Finite T] [IsPretransitive M X]
    (cost : ComponentInput.{u}) (prim : IsPreprimitive G X)
    (faith : Function.Injective (conjugate M)) (high : 25 ≤ Nat.card X)
    (large : Nat.card X < Nat.card M) (small : viewed q x ≠ ⊤)
    (na : ∀ l, ¬ Factors.Alternating T l) :
    bits G ≤ budget (Nat.card X) := by
  obtain ⟨i,b⟩ := D.order faith
  obtain ⟨B,t,w,s,e⟩ := D.component prim large small i
  have v := cost T D.na na _ (D.inner_mem i) B t w
  exact (count b).trans (pay_component D.pos high (coset_degree _ D.na w) s e v)

end Rows

end QIso.Supplement.Primitive

namespace QIso.Supplement
open Primitive Factors Diagonal MulAction Soluble
universe u

theorem ComponentInput.full (cost : ComponentInput.{u}) : Factors.PrimitiveSize.{u} := by
  intro G X _ _ _ _ _ prim k
  by_cases small : Nat.card X ≤ 24
  · exact Or.inl small
  have high : 25 ≤ Nat.card X := by omega
  right
  haveI : Nontrivial G := by
    obtain ⟨a,b,n⟩ := exists_pair_ne X
    obtain ⟨g,p⟩ := exists_smul_eq G a b
    exact ⟨⟨1,g,fun e => n (by simpa [←e] using p)⟩⟩
  obtain ⟨M,_,atom⟩ := Socle.atom_inside (G := G) (A := ⊤) inferInstance top_ne_bot
  letI := atom.normal
  haveI := Primitive.transitive k prim atom.nonzero
  by_cases reg : Nat.card M ≤ Nat.card X
  · exact Or.inr (regular k reg)
  have big := lt_of_not_ge reg
  have faithful := faithful_conjugation k prim big
  obtain ⟨T,_,_,q,h,b⟩ := simple_factor atom (nonabelian k big)
  letI : Finite T := Finite.of_surjective _ h
  let x := Classical.arbitrary X
  obtain ⟨D⟩ := rows x atom h b
  by_cases u : viewed q x = ⊤
  · exact Or.inr (D.diagonal_cost faithful high k u)
  by_cases alt : ∃ l, Factors.Alternating T l
  · obtain ⟨l,t⟩ := alt
    exact D.alternating faithful high u t
  exact Or.inr (D.other cost prim faithful high big u (fun i z => alt ⟨i,z⟩))

end QIso.Supplement
