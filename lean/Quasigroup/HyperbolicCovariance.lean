import Quasigroup.HyperbolicIsometry

/-! Transport under a linear isometry. In particular, fixing the defining vectors centralizes the move. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

structure Safe (s : Shape K) (g : Aut I K) : Prop where
  form : ∀ x y, s.form (g x) (g y) = s.form x y
  quad : s.Skew → ∀ x, singular (g x) = singular x

theorem Flat.safe (h : Flat s u v) : Safe s h.aut :=
  ⟨h.isometry,h.quadratic⟩

theorem Safe.one : Safe s (1 : Aut I K) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Safe.mul (a : Safe s g) (b : Safe s h) : Safe s (g*h) :=
  ⟨fun x y => (a.form _ _).trans (b.form x y),
    fun sk x => (a.quad sk _).trans (b.quad sk x)⟩

omit [Fintype I] in
theorem cancel (g : Aut I K) (z : V I K) : g (g⁻¹ z) = z := g.apply_symm_apply z

omit [Fintype I] in
theorem cancel' (g : Aut I K) (z : V I K) : g⁻¹ (g z) = z := g.symm_apply_apply z

theorem Safe.inv (h : Safe s g) : Safe s g⁻¹ := by
  exact ⟨fun x y => by rw [← h.form (g⁻¹ x) (g⁻¹ y),cancel,cancel],
    fun sk x => by rw [← h.quad sk (g⁻¹ x),cancel]⟩

theorem Safe.null (h : Safe s g) (a : Null s u) : Null s (g u) :=
  ⟨(h.form _ _).trans a.polar,fun sk => (h.quad sk _).trans (a.quad sk)⟩

theorem Safe.flat (h : Safe s g) (a : Flat s u v) : Flat s (g u) (g v) :=
  ⟨h.null a.fst,h.null a.snd,(h.form _ _).trans a.perp⟩

theorem Safe.pair (h : Safe s g) (a : Pair s u v) : Pair s (g u) (g v) :=
  ⟨h.null a.fst,h.null a.snd,(h.form _ _).trans a.unit⟩

theorem Safe.moves (h : Safe s g) (u v z : V I K) :
    g (move s u v z) = move s (g u) (g v) (g z) := by
  rw [move,move,h.form,h.form,map_add,map_add,map_smul,map_smul]

theorem Safe.transport (h : Safe s g) (t : Flat s u v) :
    g*t.aut*g⁻¹ = (h.flat t).aut := by
  apply LinearEquiv.ext
  intro z
  change g (move s u v (g⁻¹ z)) = move s (g u) (g v) z
  rw [h.moves,cancel]

theorem Safe.comm (h : Safe s g) (t : Flat s u v) (a : g u = u) (b : g v = v) :
    Commute g t.aut := by
  apply LinearEquiv.ext
  intro z
  change g (move s u v z) = move s u v (g z)
  rw [h.moves,a,b]

end QIso.Hyperbolic

