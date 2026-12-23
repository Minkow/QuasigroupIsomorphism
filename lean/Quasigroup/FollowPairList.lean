import Quasigroup.FollowPoint

/-! Count the two nested lists of choices. The extension is a subtable of a subtable of the original input, so at most n² point pairs suffice. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

theorem flat_length {I : Type v} {J : Type w} (a : List I) (f : I → List J) (m k : ℕ)
    (h : a.length ≤ m) (t : ∀ i, (f i).length ≤ k) :
    (a.flatMap f).length ≤ m*k := by
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  clear h
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm _ k]
    exact Nat.add_le_add (t i) ih

namespace View
variable (V : View (pos H (p::L)) Q)
  (W : Chart p n z) (c : ReadyFor (H.scope p.mark) V.localStage z)
  (x y : ↥W.U.extension)

def fromLayout (Z : V.Layouts c) := univ.toList.flatMap (V.fromPoints W c Z x y)

def proposals := (V.charts W c).flatMap (V.fromLayout W c x y)

theorem pair_cap (ambient : Fintype.card α ≤ n)
    (few : (V.charts W c).length ≤ tickets n z) :
    (V.proposals W c x y).length ≤ pairCount n z H (W.oneBlock x) (W.oneBlock y) := by
  rw [pairCount,pairSlots,mul_assoc]
  apply flat_length _ _ _ _ few
  intro Z
  apply flat_length
  · rw [length_toList,card_univ,Fintype.card_prod,Fintype.card_coe,pow_two]
    have e : Z.extension.card ≤ n :=
      (card_le_univ Z.extension).trans ((V.stage.local_card _).trans ambient)
    exact Nat.mul_le_mul e e
  intro q
  exact V.menu_length _ _ _ _ _ _

theorem pair_sub {U : View (enlarged H (p::L) (W.both x y)) Q}
    (h : U ∈ V.proposals W c x y) : U.live ⊆ V.live := by
  obtain ⟨Z,_,a⟩ := List.mem_flatMap.mp h
  obtain ⟨q,_,b⟩ := List.mem_flatMap.mp a
  exact V.menu_sub _ _ _ _ b

theorem pair_cover (h : Stage.LargePair W.U x y) (ambient : Fintype.card α ≤ n)
    (g : Perm α) (m : g ∈ V.live) :
    (V.proposals W c x y).length ≤ pairCount n z H (W.oneBlock x) (W.oneBlock y) ∧
      ∃ U ∈ V.proposals W c x y, g ∈ U.live := by
  obtain ⟨j,d,rfl,t⟩ := V.nested m
  obtain ⟨few,Z,a,e⟩ := V.lists W c t.1
  obtain ⟨q,U,b,u⟩ := V.points_live W c Z x y h m t e
  exact ⟨V.pair_cap W c x y ambient few,U,List.mem_flatMap.mpr ⟨Z,a,
    List.mem_flatMap.mpr ⟨q,mem_toList.mpr (mem_univ _),b⟩⟩,u⟩

def pair (h : Stage.LargePair W.U x y) (ambient : Fintype.card α ≤ n) :
    Fork V (enlarged H (p::L) (W.both x y)) (pairCount n z H (W.oneBlock x) (W.oneBlock y)) :=
  if a : ReadyFor (H.scope p.mark) V.localStage z then
    Fork.cap V _ (V.proposals W a x y) (fun _ r => V.pair_sub W a x y r)
      (V.pair_cover W a x y h ambient)
  else Fork.nil fun _ v => a (V.prepared v W.r)

end View

end QIso.Follow

