import Quasigroup.TargetTable

/-! A single pass through the stored rows lifts any realizable target tuple. At the next level the prescribed images are multiplied by the inverse representative. -/
set_option autoImplicit false
namespace QIso.Sims.Target
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X] [Fintype X]
  {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

include ok

theorem read (U : List X) (S : List G) (q : X → X) {g : G} (m : g ∈ groupOf S)
    (hit : ∀ x ∈ U, g • x = q x) :
    let a := follow (build member U S).rows q
    a ∈ groupOf S ∧ ∀ x ∈ U, a • x = q x := by
  induction U generalizing S q g with
  | nil => exact ⟨(groupOf S).one_mem,by simp⟩
  | cons x U ih =>
    obtain ⟨r,e⟩ := Position.covers S (y := x) m
    rw [hit _ (.head _)] at e
    obtain ⟨a,b⟩ := Position.found S e
    let T := select member (Position.generators S x)
    have h : groupOf T = groupOf S ⊓ stabilizes x := by
      rw [Short.generates ok,Position.stab]
    let q' := fun z => r⁻¹ • q z
    have m' : r⁻¹*g ∈ groupOf T := by
      rw [h]
      exact ⟨(groupOf S).mul_mem ((groupOf S).inv_mem a) m,
        show (r⁻¹*g) • x = x by rw [mul_smul,hit _ (.head _),←b,inv_smul_smul]⟩
    have t := ih T q' m' (fun y hy => by rw [mul_smul,hit _ (.tail x hy)])
    let w := follow (build member U T).rows q'
    have z : w ∈ groupOf T := t.1
    rw [h] at z
    have d : follow (build member (x::U) S).rows q = r*w := by
      change (Position.locate S x (q x)).getD 1 *
        follow (build member U T).rows (fun y => ((Position.locate S x (q x)).getD 1)⁻¹ • q y) = _
      rw [e]
      rfl
    rw [d]
    refine ⟨(groupOf S).mul_mem a z.1,?_⟩
    intro y hy
    rw [mul_smul]
    rcases List.mem_cons.mp hy with rfl|u
    · rw [show w • y = y from z.2,b]
    rw [show w • y = r⁻¹ • q y from t.2 y u,smul_inv_smul]

theorem realize (U : List X) (S : List G) (q : X → X) {g : G} (m : g ∈ groupOf S)
    (hit : ∀ x ∈ U, g • x = q x) :
    let a := follow (prepare member U S).rows q
    a ∈ groupOf S ∧ ∀ x ∈ U, a • x = q x := by
  have u : g ∈ groupOf (select member S) := by rwa [Short.generates ok]
  have t := read ok U _ q u hit
  rw [Short.generates ok] at t
  exact t

end QIso.Sims.Target
