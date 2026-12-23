import Quasigroup.BatchKeysList

/-! Coordinate elements generate an arbitrary finite direct product, even when each coordinate is nonabelian. Use only injectivity of the profile map in this direction. -/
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

theorem kernel :
    groupOf (pieces U f (grid U f a m d w top low)) =
      U.single (paint P f) ⊓ (MonoidHom.fst G (Perm α)).ker := by
  let B := grid U f a m d w top low
  let T := groupOf (pieces U f B)
  let E := U.single (paint P f)
  let L := (U.base (paint P f)).ker
  let M := (T.comap E.subtype).comap L.subtype
  let π := U.profiles (paint P f)
  refine le_antisymm (sound _ _ _) ?_
  intro y h
  let z : K U f := ⟨⟨y,h.1⟩,h.2⟩
  have success : π z ∈ M.map π := by
    apply Submonoid.pi_mem_of_mulSingle_mem
    intro i
    obtain ⟨x,hx,e⟩ := coverage U f i a m d w top low z
    exact ⟨elt U f i x,Subgroup.subset_closure (listed U f i B x hx),profile U f i z x e⟩
  obtain ⟨t,ht,e⟩ := success
  have p : z ∈ M := (U.injective _ e) ▸ ht
  exact p

theorem length :
    (pieces U f (grid U f a m d w top low)).length ≤ n * n^k := by
  let B := grid U f a m d w top low
  have bound (L : List V.Names) :
      (L.flatMap (fun i => (B.get i).maps.map (fun x => ((1:G),slice U f i x)))).length ≤
        L.length * n^k := by
    induction L with
    | nil => simp
    | cons y L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,add_mul,
        one_mul,add_comm]
      apply Nat.add_le_add ih
      unfold B grid
      rw [at_name]
      exact few_maps _ _ _ _ _ _ _ _ _ _ _ _
  refine (bound (deck V).entries).trans (Nat.mul_le_mul_right _ ?_)
  rw [FlagScan.Deck.size,← Nat.card_eq_fintype_card]
  exact names_cap m

end QIso.BatchKeys

