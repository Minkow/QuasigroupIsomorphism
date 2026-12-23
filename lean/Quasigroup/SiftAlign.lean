import Quasigroup.SiftPrefix

/-! Recover a group element from a prescribed list of point images.
The computed candidate always belongs to the subgroup. Whenever
the images are realizable, the candidate realizes all of them. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

def first (x y : X) (T : List G) :=
  (((1:G)::T).find? fun t => decide (t • x = y)).getD 1

def align : List X → List G → (X → X) → G
  | [], _, _ => 1
  | x::U, T, q =>
    let t := first x (q x) T
    t * align U (below x T) (fun y => t⁻¹ • q y)

theorem first_mem (x y : X) (T : List G) : first x y T ∈ groupOf T := by
  unfold first
  cases h : ((1:G)::T).find? (fun t => decide (t • x = y)) with
  | none => exact (groupOf T).one_mem
  | some t => exact entry (List.mem_of_find?_eq_some h)

theorem align_mem (U : List X) (T : List G) (q : X → X) : align U T q ∈ groupOf T := by
  induction U generalizing T q with
  | nil => exact (groupOf T).one_mem
  | cons x U ih =>
    rw [align]
    exact (groupOf T).mul_mem (first_mem _ _ _) (below_group le_rfl (ih (below x T) _)).1

variable {V : List X}

theorem realize {q : X → X} (sol : ∀ x ∈ U, g • x = q x)
    (p : sift (U ++ V) T g = none) : ∀ x ∈ U, align U T q • x = q x := by
  induction U generalizing g T q with
  | nil => simp
  | cons x U ih =>
    rw [List.cons_append,sift] at p
    cases h : lookup x T g with
    | none => simp [h] at p
    | some t =>
      rw [h] at p
      have equal : first x (q x) T = t := by
        rw [←sol x (.head _)]
        change (lookup x T g).getD 1 = t
        rw [h]; rfl
      let k := fun y => t⁻¹ • q y
      have sub : ∀ y ∈ U, (t⁻¹*g) • y = k y :=
        fun y m => by rw [mul_smul,sol y (.tail _ m)]
      have f : align U (below x T) k • x = x :=
        (below_group le_rfl (align_mem U (below x T) k)).2
      intro y m
      rw [align,equal]
      change (t * align U (below x T) k) • y = _
      rw [mul_smul]
      rcases List.mem_cons.mp m with rfl|m
      · have w := (found h).2
        rw [mul_smul,inv_smul_eq_iff] at w
        rw [f,←w,sol y (.head _)]
      rw [ih sub p y m]
      exact smul_inv_smul t (q y)

theorem alignment [Finite X] {b : ℕ} (size : Nat.card X ≤ b)
    (base : Base (⊤ : Subgroup G) (U ++ V)) (S : List G) (q : X → X)
    (m : g ∈ groupOf S) (sol : ∀ x ∈ U, g • x = q x) :
    let a := align U (table (U ++ V) b S) q
    a ∈ groupOf S ∧ ∀ x ∈ U, a • x = q x := by
  obtain ⟨e,h⟩ := built size base S
  rw [←e] at m ⊢
  exact ⟨align_mem _ _ _,realize sol ((member_iff base h g).mpr m)⟩

end QIso.Sims
