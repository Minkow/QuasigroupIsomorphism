import Quasigroup.SiftSound

/-! Count distinct images at each level, conditional on fixation
of all earlier base points. The table grows only on a failure.
Each such failure increases the sum strictly. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

def images (x : X) (T : List G) := (T.map (· • x)).toFinset

def score : List X → List G → ℕ
  | [], _ => 0
  | x::U, T => (images x T).card + score U (below x T)

theorem image_insert (x : X) (T : List G) (r : G) :
    images x (r::T) = insert (r • x) (images x T) := by simp [images]

theorem image_le (x : X) (T : List G) (r : G) :
    (images x T).card ≤ (images x (r::T)).card := by
  rw [image_insert]
  exact Finset.card_le_card (Finset.subset_insert _ _)

theorem filter_insert (x : X) (T : List G) (r : G) :
    below x (r::T) = if r • x = x then r::below x T else below x T := by
  simp [below,Position.fixes,List.filter_cons]

theorem score_mono (U : List X) (T : List G) (r : G) :
    score U T ≤ score U (r::T) := by
  induction U generalizing T with
  | nil => exact le_rfl
  | cons x U ih =>
    rw [score,score,filter_insert]
    refine Nat.add_le_add (image_le _ _ _) ?_
    split
    · exact ih _
    exact le_rfl

theorem progress (e : sift U T g = some r) : score U T < score U (r::T) := by
  induction U generalizing T g with
  | nil => contradiction
  | cons x U ih =>
    rw [sift] at e
    cases h : lookup x T g with
    | none =>
      rw [h] at e
      have eq : g = r := Option.some.inj e
      subst r
      have fresh : g • x ∉ images x T := by
        intro m
        obtain ⟨t,ht,k⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
        exact missed h t (.tail _ ht) k
      rw [score,score,image_insert,Finset.card_insert_of_notMem fresh,filter_insert]
      refine Nat.add_lt_add_of_lt_of_le (Nat.lt_succ_self _) ?_
      split
      · exact score_mono _ _ _
      exact le_rfl
    | some t =>
      rw [h] at e
      have d := fixes_old e (found h).2
      rw [score,score,filter_insert,if_pos d]
      exact Nat.add_lt_add_of_le_of_lt (image_le _ _ _) (ih e)

theorem maximum [Finite X] (U : List X) (T : List G) :
    score U T ≤ U.length * Nat.card X := by
  letI := Fintype.ofFinite X
  induction U generalizing T with
  | nil => simp [score]
  | cons x U ih =>
    rw [score,List.length_cons,Nat.succ_mul,Nat.add_comm (_*_)]
    refine Nat.add_le_add ?_ (ih _)
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _

end QIso.Sims
