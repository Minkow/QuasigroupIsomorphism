import Quasigroup.PatchChange
import Quasigroup.ChartIso

/-! Pass from a marked incidence isomorphism to equality of every
short-word comparison, allowing different choices of all charts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective.Change
open Geometry Geometry.Rank Geometry.Term Finset World
universe u
variable {X Y : Type u} [DecidableEq X] [DecidableEq Y] {B : Frame X} {C : Frame Y}
    {W : World B} {Z : World C} (u : Change W Z) {G : Patch C}

theorem read_eq (a : W.Letter) (h : C.In G.area (u.letters a).val) :
    read (u.pull G) a = read G (u.letters a) :=
  u.eval G ((u.inside G a.val).mpr h)

theorem neg (a : W.Letter) : u.letters (-a) = -u.letters a := by
  obtain ⟨F,h⟩ := (u.letters a).present
  have k := Letter.neg_placed (a := a) ((u.inside F a.val).mpr h)
  have l := (u.placed F _ _).mp k
  have e : F.Placed (u.label (-a).val) (-(show F.V from read (u.pull F) a)) := l
  rw [u.read_eq a h] at e
  exact Letter.ext (e.same_label (Letter.neg_placed h))

theorem args_map (t : Term W.Letter) :
    (rename u.letters t).args = t.args.image u.letters := by
  cases t <;> simp [args,rename]

theorem read_term (t : Term W.Letter) (h : contains G (rename u.letters t).args) :
    value (read (u.pull G)) t = value (read G) (rename u.letters t) := by
  rw [u.args_map] at h
  have e (a) (ha : a ∈ t.args) :
      (show G.V from read (u.pull G) a) = read G (u.letters a) :=
    u.read_eq a (h _ (mem_image_of_mem _ ha))
  cases t with
  | atom a => exact e a (by simp [args])
  | edge a b c =>
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (e b (by simp [args])) (e a (by simp [args])))
      (e c (by simp [args]))
  | pair a b c d =>
    exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (e b (by simp [args])) (e a (by simp [args])))
      (congrArg₂ (· + ·) (e c (by simp [args])) (e d (by simp [args])))
  | four a b c d =>
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (e a (by simp [args])) (e b (by simp [args])))
      (congrArg₂ (· + ·) (e c (by simp [args])) (e d (by simp [args])))

theorem orient (t : Term W.Letter) :
    u.label (World.label t) = World.label (rename u.letters t) := by
  let w := rename u.letters t
  obtain ⟨F,h⟩ := common_patch w.args w.small
  have q : contains (u.pull F) t.args := by
    intro a ha
    apply (u.inside F _).mpr
    apply h (u.letters a)
    unfold w
    rw [u.args_map]
    exact mem_image_of_mem _ ha
  have b := (u.placed F _ _).mp (label_placed q t.self)
  rw [u.read_term t h] at b
  exact b.same_label (label_placed h w.self)

theorem rank (S : Finset (Term W.Letter)) :
    W.atlas.R.r S = Z.atlas.R.r (S.image (rename u.letters)) := by
  change B.N.r (S.biUnion fun t => B.support (World.label t)) =
    C.N.r ((S.image (rename u.letters)).biUnion fun t => C.support (World.label t))
  rw [u.r.rank,biUnion_image,image_biUnion]
  congr 2
  funext t
  exact (u.support _).trans (congrArg C.support (u.orient t))

variable {s : ℕ} (room : W.atlas.Room s) (other : Z.atlas.Room s) (hs : 2 ≤ s)

def words : Words.Iso (Atlas.rules room hs) (Atlas.rules other hs) :=
  Atlas.wordIso room other hs u.letters u.zero u.neg u.rank

include u in
theorem gap [Fintype X] [Fintype Y] :
    (Atlas.rules room hs).gap = (Atlas.rules other hs).gap :=
  (u.words room other hs).gap hs

end QIso.Projective.Change
