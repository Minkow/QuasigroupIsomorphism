import Supplement.PolarModel.Levi

/-!
# Lifting singular shears

The two arguments need not be independent. In particular the same
definition treats proportional directions in a symplectic space
and in a marked orthogonal space. We require both singularity tests.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting Moving
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {g h : G}
  {s t : Recognition.Derived O}

structure Arrow (O : Model K W) (x y : W) : Prop where
  fst : Singular O x
  snd : Singular O y
  orth : O.B x y = 0

theorem Arrow.swap (u : Arrow O x y) : Arrow O y x := ⟨u.snd,u.fst,O.B.flip_zero u.orth⟩

theorem Arrow.scale (u : Arrow O x y) (c : K) : Arrow O x (c • y) :=
  ⟨u.fst,u.snd.scale c,by rw [O.B.scale,u.orth,mul_zero]⟩

theorem Arrow.add (u : Arrow O x y) (v : Arrow O x z) (h : O.B y z = 0) :
    Arrow O x (y+z) :=
  ⟨u.fst,u.snd.add v.snd h,by rw [O.B.add,u.orth,v.orth,zero_add]⟩

theorem Arrow.image (u : Arrow O x y) (s : Recognition.Derived O) :
    Arrow O (s.val x) (s.val y) :=
  ⟨u.fst.image (inside O s.property),u.snd.image (inside O s.property),
    ((inside O s.property).1 x y).trans u.orth⟩

theorem power (p : ℕ) [CharP K p] (a : Arrow O x y) (u : Short O x y s.val) : s ^ p = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro w
  have f : s.val (step O x y w) = step O x y w :=
    u.slide.fixes (step_orth O _ _ a.fst.1 a.orth _) (step_orth O _ _ a.swap.orth a.snd.1 _)
  have r (n : ℕ) : (s^n).val w = w + n • step O x y w := by
    induction n with
    | zero => rw [pow_zero,zero_smul,add_zero]; rfl
    | succ n ih =>
      rw [pow_succ']
      change s.val ((s^n).val w) = _
      rw [ih,map_add,map_nsmul,f,u,succ_nsmul]
      abel
  rw [r,←Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul,add_zero]
  rfl

structure Above (π : G →* Projectivization (fullGroup O)) (p : ℕ) (x y : W) (g : G) : Prop where
  tors : g ^ p = 1
  rep : ∃ s : Recognition.Derived O, π g = project O s ∧ Short O x y s.val

theorem Above.unique (c : Cover π p) (u : Above π p x y g) (v : Above π p x y h) :
    g = h := by
  obtain ⟨s,l,m⟩ := u.rep
  obtain ⟨t,r,n⟩ := v.rep
  have eq : s = t := Subtype.ext (LinearEquiv.ext fun w => (m w).trans (n w).symm)
  exact c.unique u.tors v.tors (by rw [l,r,eq])

structure Roots (π : G →* Projectivization (fullGroup O)) (p : ℕ) where
  cover : Cover π p
  high : 35 < finrank K W
  T : W → W → G
  spec : ∀ {x y}, Arrow O x y → Above π p x y (T x y)

theorem roots [Finite K] [Finite W] [CharP K p] (c : Cover π p) (hi : 35 < finrank K W) :
    Nonempty (Roots π p) := by
  have h (x y : W) : ∃ g, Arrow O x y → Above π p x y g := by
    by_cases b : Arrow O x y
    · obtain ⟨r,e⟩ := derived_root (by omega) b.fst b.snd b.orth
      obtain ⟨g,u,v⟩ := c.lift (project O r) (by rw [←map_pow,power p b (s := r) e,map_one])
      exact ⟨g,fun _ => ⟨v,r,u,e⟩⟩
    exact ⟨1,fun a => (b a).elim⟩
  choose T t using h
  exact ⟨c,hi,T,fun {x y} => t _ _⟩

end QIso.Supplement.PolarModel
