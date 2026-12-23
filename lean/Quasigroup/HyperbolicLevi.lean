import Quasigroup.HyperbolicTrack

/-! Two copies of the same special linear group will suffice. Both are embedded in the elementary group, even if the conjugating isometry lies outside that group. -/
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

theorem unique {L : SpecialLinearGroup I K} (a : Signed.Tracks L g) (b : Signed.Tracks L h)
    (m : Safe s g) (n : Safe s h) : g = h := by
  apply LinearEquiv.ext
  intro z
  apply Prod.ext
  · exact (a.first z).trans (b.first z).symm
  exact Frame.ext_half (s := s) (fun x => (a.second (s := s) m.form z x).trans
    (b.second (s := s) n.form z x).symm)

def levi (s : Shape K) : SpecialLinearGroup I K →* Aut I K where
  toFun L := (liftable s L).choose
  map_one' := unique (liftable s _).choose_spec.2 .one (safe (liftable s _).choose_spec.1) .one
  map_mul' L M := unique (liftable s _).choose_spec.2
    ((liftable s L).choose_spec.2.mul (liftable s M).choose_spec.2)
    (safe (liftable s _).choose_spec.1)
    ((safe (liftable s L).choose_spec.1).mul (safe (liftable s M).choose_spec.1))

theorem levi_mem (s : Shape K) (L : SpecialLinearGroup I K) : levi s L ∈ group s [] :=
  (liftable s L).choose_spec.1

theorem levi_tracks (s : Shape K) (L : SpecialLinearGroup I K) : Signed.Tracks L (levi s L) :=
  (liftable s L).choose_spec.2

theorem levi_injective (s : Shape K) : Function.Injective (levi (I := I) s) := by
  intro L M e
  exact (levi_tracks s L).matrix (e.symm ▸ levi_tracks s M)

theorem mixed (f : Flat s (high r) (low t)) : levi s (slide f.perp) = f.aut :=
  unique (levi_tracks s _) (tracks f) (safe (levi_mem s _)) f.safe

def copy (s : Shape K) (g : Aut I K) : SpecialLinearGroup I K →* Aut I K :=
  (MulAut.conj g).toMonoidHom.comp (levi s)

theorem copy_apply (s : Shape K) (g : Aut I K) (L : SpecialLinearGroup I K) :
    copy s g L = g * levi s L * g⁻¹ := rfl

theorem copy_le (e : Safe s g) : (copy s g).range ≤ group s [] := by
  rintro _ ⟨L,rfl⟩
  exact conjugate e (fun _ _ => by simp [Free]) (levi_mem s L)

end QIso.Hyperbolic

