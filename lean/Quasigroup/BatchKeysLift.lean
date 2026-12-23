import Quasigroup.BatchKeysImage

/-! Lift only the thinned list of base generators. Each one is accompanied by a single cached table of row answers and a bound for that table. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchKeys
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot BatchAll
open BatchMove
variable [Fintype α] (U : Family.Base V G) (f : α → D) (i j : V.Names)
variable (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n) (d : Display U)
    (w : NameBoard.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
    (low : Cap V (original P f) k)
variable (u : Image U f n)

structure Lift (U : Family.Base V G) (f : α → D) (n c : ℕ) (ε : ℝ) where
  pair : G × Perm α
  valid : pair ∈ U.single (paint P f)
  cost : ℕ
  paid : (cost:ℝ) ≤ n * fee n (BatchFee.step c) ε

def lift (g : {x // x ∈ u.keys}) : Lift U f n c ε :=
  have h : g.val ∈ target U f := by
    rw [← u.exact]
    exact Subgroup.subset_closure (show g.val ∈ {x | x ∈ u.keys} from g.property)
  let y := extract a m d w top low ((proj_iff U f a m d _).mpr h)
  ⟨(g.val,y.perm),y.ok,y.spent,y.paid⟩

def above := u.keys.attach.map (lift U f a m d w top low u)

def keys (L : List (Lift U f n c ε)) := L.map Lift.pair

omit [Fintype α] in
theorem acts (L : List (Lift U f n c ε)) :
    {x | x ∈ keys U f L} ⊆ U.single (paint P f) := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact y.valid

theorem proj_keys :
    (keys U f (above U f a m d w top low u)).map (proj G α) = u.keys := by
  rw [keys,above,List.map_map,List.map_map]
  exact List.attach_map_subtype_val _

theorem onto :
    Subgroup.closure ((proj G α) '' {x | x ∈ keys U f (above U f a m d w top low u)}) =
      target U f := by
  rw [←u.exact]
  apply congrArg Subgroup.closure
  ext g
  change (∃ x, x ∈ keys U f (above U f a m d w top low u) ∧ proj G α x = g) ↔ g ∈ u.keys
  rw [←List.mem_map,proj_keys]

end QIso.BatchKeys

