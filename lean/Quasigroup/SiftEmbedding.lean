import Quasigroup.SiftProjection

/-! When the projection is injective, the same base is faithful upstairs. Align all lifts with one table, without any kernel list. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {C : Type v} [Group C]
  {X : Type w} [MulAction C X] (π : G →* C) (U : List X)

theorem base_over (inj : Function.Injective π) (bc : Base (⊤ : Subgroup C) U) :
    letI := MulAction.compHom X π
    Base (⊤ : Subgroup G) U := by
  letI := MulAction.compHom X π
  intro g _ h
  exact inj ((bc (π g) (Subgroup.mem_top _) h).trans (map_one π).symm)

variable [DecidableEq X]

def embedded (b : ℕ) (S : List G) : Lifter G C :=
  letI := MulAction.compHom X π
  let T := table (U ++ []) b S
  ⟨[],fun c => align U T (fun x => c • x)⟩

theorem embedded_exact [Finite X] {b : ℕ} (sz : Nat.card X ≤ b)
    (inj : Function.Injective π) (bc : Base (⊤ : Subgroup C) U) (S : List G) :
    Exact (embedded π U b S) π S := by
  letI := MulAction.compHom X π
  constructor
  · have e : π.ker = ⊥ := bot_unique fun g m =>
      Subgroup.mem_bot.mpr (inj ((MonoidHom.mem_ker.mp m).trans (map_one π).symm))
    simp [embedded,groupOf,e]
  intro c h
  obtain ⟨g,hg,e⟩ := Subgroup.mem_map.mp h
  have a : Base (⊤ : Subgroup G) (U ++ []) := by
    rw [List.append_nil]
    exact base_over π U inj bc
  have eq : ∀ x ∈ U, g • x = c • x := fun x _ =>
    show π g • x = c • x by rw [e]
  obtain ⟨m,t⟩ := alignment (V := []) sz a S (fun x => c • x) hg eq
  refine ⟨m,?_⟩
  apply inv_mul_eq_one.mp
  apply bc _ (Subgroup.mem_top _)
  intro x hx
  rw [mul_smul]
  apply inv_smul_eq_iff.mpr
  exact (t x hx).symm

theorem embedded_length {b : ℕ} {S : List G} {s : State C} {g : G} {L : List G}
    (h : (embedded π U b S).pull s = some (g,L)) :
    ∃ c R, s = some (c,R) ∧ L.length = R.length := by
  obtain ⟨c,R,e,k⟩ := (embedded π U b S).size h
  exact ⟨c,R,e,by simpa only [embedded,List.length_nil,zero_add] using k⟩

end QIso.Sims

