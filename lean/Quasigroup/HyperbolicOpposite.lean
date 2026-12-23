import Quasigroup.HyperbolicTests

/-! Both orientations of a mixed edge occur in a Levi copy. Reversal rescales the endpoint by the symmetry scalar. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable [DecidableEq I] {r t : I → K}

def Opp (u v : V I K) :=
  (u = high u.1 ∧ v = low v.2) ∨ (u = low u.2 ∧ v = high v.1)

omit [DecidableEq I] in
theorem reverse_move (s : Shape K) (u v z : V I K) :
    move s v u z = move s u (s.η • v) z := by
  rw [move,move,scale',smul_smul,flip s u z,flip s v z,
    neg_mul s.η (s.σ (s.form u z)),neg_mul s.η (s.σ (s.form v z)),neg_neg,mul_comm (s.σ (s.form u z))]
  have e : -(s.σ s.η * -(s.η * s.σ (s.form v z))) = s.σ (s.form v z) := by
    rw [mul_neg,neg_neg,←mul_assoc,mul_comm (s.σ s.η),s.norm,one_mul]
  rw [e,add_right_comm]

omit [DecidableEq I] in
theorem Flat.reversed (q : Flat s u v) :
    q.swap.aut = (q.right s.η).aut := LinearEquiv.ext (reverse_move _ _ _)

theorem in_copy {P : Subgroup (Aut I K)} (b : Binds s (P.comap (copy s g)) S)
    (m : Free s S (high r)) (n : Free s S (low t)) (e : Flat s (high r) (low t)) :
    g*e.aut*g⁻¹ ∈ P := by
  have h : levi s (slide e.perp) ∈ fixed S := by
    rw [mixed e]
    exact fixed_iff.mpr fun z l => e.fix (m z l) (n z l)
  have f : copy s g (slide e.perp) ∈ P := b _ h
  rwa [copy_apply,mixed e] at f

def Mixed (s : Shape K) (P : Subgroup (Aut I K)) (g : Aut I K) (S : List (V I K)) :=
  ∀ {u v}, Free s S u → Free s S v → Opp u v → ∀ d : Flat s u v, g*d.aut*g⁻¹ ∈ P

theorem Binds.mixed {P : Subgroup (Aut I K)} (b : Binds s (P.comap (copy s g)) S) :
    Mixed s P g S := by
  intro u v m n a d
  rcases u with ⟨u,w⟩
  rcases v with ⟨v,z⟩
  simp only [Opp,high,low,Prod.mk.injEq,true_and,and_true] at a
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact in_copy b m n d
  have e : s.η • low w = low (s.η • w) := (low_smul _ _).symm
  have h := d.swap.right s.η
  have r : Flat s (high v) (low (s.η • w)) := by rw [←e]; exact h
  have t : d.aut = r.aut := by
    apply LinearEquiv.ext
    intro x
    rw [d.eval,r.eval,←e]
    exact reverse_move s (high v) (low w) x
  rw [t]
  exact in_copy b n (by rw [←e]; exact m.smul _) r

end QIso.Hyperbolic

