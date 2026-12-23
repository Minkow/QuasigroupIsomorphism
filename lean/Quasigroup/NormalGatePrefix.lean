import Quasigroup.NormalGateProjection
import Quasigroup.SiftInspections

/-! Price a membership call even if its table is built from scratch. The kernel projection is built only once and its base prefix is filtered explicitly. -/
set_option autoImplicit false
namespace QIso.NormalGate
open Short Separation Subgroup
universe u v w
variable {G : Type u} [Group G] {S T U : List G} {b : ℕ}
    {N A : Subgroup G}
set_option maxHeartbeats 950000

variable {C : Type u} [Group C] {X : Type v} {Y : Type w}
  [MulAction C X] [MulAction G Y] [DecidableEq X] [DecidableEq Y]
  (π : G →* C) (U : List X) (V : List Y) (d m : ℕ)

def trimReads : List Y → List G → ℕ
  | [], _ => 0
  | y::L, T => T.length + trimReads L (Sims.below y T)

theorem trim_le (V : List Y) (T : List G) : trimReads V T ≤ V.length*T.length := by
  induction V generalizing T with
  | nil => simp [trimReads]
  | cons y V ih =>
    rw [trimReads,List.length_cons,Nat.succ_mul,add_comm (V.length*_)]
    exact Nat.add_le_add le_rfl ((ih _).trans
      (Nat.mul_le_mul_left _ (List.length_filter_le _ _)))

def price (g : G) (T : List G) :=
  1 + Sims.buildCost V m T + Sims.reads V (Sims.prepare V m T).keys g

def perKey (v m b : ℕ) := 1 + Sims.perBuild v (v*m) b + Sims.perSift v (v*m)

theorem price_le (g : G) (L : List G) (len : L.length ≤ b) :
    price V m g L ≤ perKey V.length m b :=
  Nat.add_le_add (Nat.add_le_add_left (Sims.build_bound len V m) _) (Sims.prepared_reads ..)

def prelude (S : List G) :=
  letI := Sims.joined π X Y
  let A : List (X ⊕ Y) := U.map Sum.inl
  let W := A ++ V.map Sum.inr
  Sims.buildCost W (d+m) S + trimReads A (Sims.table W (d+m) S)

def perPrelude (u v d m s : ℕ) :=
  Sims.perBuild (u+v) ((u+v)*(d+m)) s + u*((u+v)*(d+m))

theorem prelude_le (S : List G) :
    prelude π U V d m S ≤ perPrelude U.length V.length d m S.length := by
  letI := Sims.joined π X Y
  let A : List (X ⊕ Y) := U.map Sum.inl
  let W := A ++ V.map Sum.inr
  have a := Sims.build_bound (le_refl S.length) W (d+m)
  have u := (trim_le A (Sims.table W (d+m) S)).trans
    (Nat.mul_le_mul_left _ (Sims.length _ _ _))
  have len : W.length = U.length + V.length := by simp [W,A]
  rw [len] at a u
  rw [show A.length = U.length by simp [A]] at u
  exact Nat.add_le_add a u

end QIso.NormalGate

