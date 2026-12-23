import Quasigroup.WittModel

/-! Transport a marked form along a scalar identification, on the same additive space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

variable {F : Type v} [Field F] [Module F X]
  (e : K ≃+* F) (same : ∀ (a : K) (x : X), e a • x = a • x)
  (O : Model K X)

def renameShape (s : Shape K) : Shape F where
  σ := (e.symm.trans s.σ).trans e
  invol t := by simp [s.invol]
  η := e s.η
  norm := by simp [←map_mul,s.norm]

theorem rename_star (s : Shape K) (a : K) :
    (renameShape e s).star (e a) = e (s.star a) := by
  change e s.η * e (s.σ (e.symm (e a))) = e (s.η * s.σ a)
  rw [e.symm_apply_apply,map_mul]

theorem rename_skew (s : Shape K) (t : s.Skew) : (renameShape e s).Skew := by
  intro u
  obtain ⟨a,rfl⟩ := e.surjective u
  rw [rename_star,←map_add,t,map_zero]

def renameForm (same : ∀ (a : K) (x : X), e a • x = a • x) (B : Form K X) : Form F X where
  σ := (e.symm.trans B.σ).trans e
  ε := e B.ε
  val x y := e (B x y)
  add x y z := by rw [B.add,map_add]
  scale u x y := by
    obtain ⟨a,rfl⟩ := e.surjective u
    rw [same,B.scale,map_mul]
  swap x y := by simp [B.swap x y]
  reg x h := B.reg _ (fun y => e.injective ((h y).trans (map_zero e).symm))

def rename (same : ∀ (a : K) (x : X), e a • x = a • x) (O : Model K X) : Model F X where
  s := renameShape e O.s
  B := renameForm e same O.B
  q x := e (O.q x)
  marked := O.marked
  twist := by simp [renameForm,renameShape,O.twist]
  sign := by simp [renameForm,renameShape,O.sign]
  plain t := by
    obtain ⟨u,h⟩ := O.plain t
    refine ⟨funext fun x => ?_,fun x => ?_⟩
    · rw [u]
      exact map_zero e
    obtain ⟨a,d⟩ := h x
    refine ⟨e a,?_⟩
    change e (O.B x x) + e a - _ = _
    rw [rename_star,←map_add,←map_sub,d,map_zero]
  extra t := by
    obtain ⟨h,q,l⟩ := O.extra t
    refine ⟨rename_skew e _ h,fun u x => ?_,fun x y => ?_⟩
    · obtain ⟨a,rfl⟩ := e.surjective u
      rw [same,q,map_mul,map_mul]
    rw [l,map_add,map_add]
    rfl

end QIso.Polar

