import Quasigroup.ParaUpper

/-! On the natural space and its endomorphisms all computations below
are over the prime field. The split parabolic acts on two halves. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

abbrev V (I K : Type*) := (I → K) × (I → K)
abbrev A (I K : Type*) [AddCommGroup K] := AddMonoid.End (V I K)

def up (X : Matrix I I K) : A I K :=
  AddMonoidHom.mk' (fun v => (v.1 + X *ᵥ v.2,v.2)) (by
    intro v w
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,mulVec_add]
      abel
    rfl)

omit [DecidableEq I] in
theorem up_apply (X : Matrix I I K) (v : V I K) : up X v = (v.1 + X *ᵥ v.2,v.2) := rfl

def parallel (s : Shape K) (k i : I) (t : K) : A I K :=
  (Side.pos.shear s k i t).prodMap (Side.neg.shear s k i t)

def actU (X : Matrix I I K) (f : A I K) : A I K :=
  (up X).comp (f.comp (up (-X)))

def actL (s : Shape K) (k i : I) (t : K) (f : A I K) : A I K :=
  (parallel s k i t).comp (f.comp (parallel s k i (-t)))

def read (d : Side) : V I K →+ (I → K) :=
  match d with
  | .pos => AddMonoidHom.fst _ _
  | .neg => AddMonoidHom.snd _ _

def place (e : Side) : (I → K) →+ V I K :=
  match e with
  | .pos => AddMonoidHom.inl _ _
  | .neg => AddMonoidHom.inr _ _

def block (d e : Side) : A I K →+ Op I K where
  toFun f := (read d).comp (f.comp (place e))
  map_zero' := AddMonoidHom.ext fun _ => map_zero (read d)
  map_add' f g := AddMonoidHom.ext fun v => map_add (read d) (f (place e v)) (g (place e v))

omit [Fintype I] in
theorem projected (d : Side) (s : Shape K) (k i : I) (t : K) (v : V I K) :
    read d (parallel s k i t v) = d.vec s k i t (read d v) := by cases d <;> rfl

omit [Fintype I] in
theorem inserted (e : Side) (s : Shape K) (k i : I) (t : K) (v : I → K) :
    parallel s k i t (place e v) = place e (e.vec s k i t v) := by
  cases e
  · exact Prod.ext rfl (map_zero (Side.neg.shear s k i t))
  exact Prod.ext (map_zero (Side.pos.shear s k i t)) rfl

omit [Fintype I] in
theorem transformed (d e : Side) (s : Shape K) (k i : I) (t : K) (f : A I K) :
    block d e (actL s k i t f) = turn d e s k i t (block d e f) := by
  apply AddMonoidHom.ext
  intro v
  change read d (parallel s k i t (f (parallel s k i (-t) (place e v)))) = _
  rw [projected,inserted]
  rfl

end QIso.Parabolic
