import Quasigroup.ScalarOrbitRun
import Quasigroup.PartialTransport

/-! Lift each coarse answer through its phases and merge all surviving cosets. The union is a coset because it is exactly the transporter of the original color table. -/
set_option autoImplicit false
namespace QIso.ScalarOrbit
open Short Glue Schreier Flatten
universe u v w a b i j
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] {n : ℕ}
open Flatten.Condition
variable (u : X ≃+ Y) (g : G)
variable [Fintype X] {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (a : State G)
variable {Z : Type a} (F : X → Z) (y : Y → Z)
    (L : List (List (Condition X Y))) (solve : List (Condition X Y) → State G)
    (sound : ∀ l ∈ L, (reply (solve l)).Correct (fun g => Loose (move u g) l))
    (cover : ∀ g : G, (∃ l ∈ L, Meets (move u g) l) ↔ ∀ x, y (move u g x) = F x)

def combine (u : X ≃+ Y) (member : G → List G → Bool)
    (L : List (List (Condition X Y))) (solve : List (Condition X Y) → State G) :=
  Soluble.shrink member <| Records.join
    (L.map fun l => run member (solve l) (tests u G l))

include ok sound cover in
theorem combine_correct :
    (reply (combine u member L solve)).Correct (fun g => ∀ x, y (move u g x) = F x) := by
  let D := goal G F (y ∘ u)
  have v (g : G) : D.accepts g ↔ ∀ x, y (move u g x) = F x :=
    forall_congr' fun _ => eq_comm
  let S := fun l => run member (solve l) (tests u G l)
  have w (g : G) : D.accepts g ↔ ∃ a ∈ L.map S, (reply a).denotes g := by
    rw [v,← cover]
    constructor
    · rintro ⟨l,b,h⟩
      exact ⟨_,List.mem_map.mpr ⟨l,b,rfl⟩,(result u ok _ l (sound l b) g).mp h⟩
    rintro ⟨a,m,h⟩
    obtain ⟨l,b,rfl⟩ := List.mem_map.mp m
    exact ⟨_,b,(result u ok _ l (sound l b) g).mpr h⟩
  intro g
  rw [combine,Soluble.shrink_eq ok]
  exact (v g).symm.trans (Records.union_correct D _ w g)

include ok in
theorem combine_size [Finite G] {x : G} {S : List G}
    (v : combine u member L solve = some (x,S)) : 2^S.length ≤ Nat.card G :=
  Soluble.short_reply ok _ v

end QIso.ScalarOrbit

