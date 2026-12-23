import Quasigroup.CorrectCoordinates

/-! Read along the axis walk starting at zero. A coefficient record consists of r first and r² second differences. Invalid records will be rejected separately. -/
set_option autoImplicit false
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


def path (x : Address n r) :=
  (List.finRange r).flatMap fun i => List.replicate (x i).val i

def position (n : ℕ) (L : List (Fin r)) : Address n r := (L.map axis).sum

theorem endpoint (x : Address n r) : position n (path x) = x := by
  have h (L : List (Fin r)) :
      position n (L.flatMap fun i => List.replicate (x i).val i) =
      (L.map fun i => (x i).val • (axis i : Address n r)).sum := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      unfold position at *
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_replicate,
        List.sum_replicate,List.map_cons,List.sum_cons]
  rw [path,h,← List.sum_toFinset _ (List.nodup_finRange r),List.toFinset_finRange,basis]

abbrev Coeff (n r : ℕ) := Address n r × (Fin r → Address n r)

def advance (c : Coeff n r) (u : Address n r × ZMod n) (i : Fin r) :
    Address n r × ZMod n :=
  (u.1+axis i,u.2+(c.1 i+∑ j, u.1 j*c.2 i j))

def read (c : Coeff n r) (x : Address n r) : ZMod n :=
  ((path x).foldr (fun i s => advance c s i) (0,0)).2

def store (q : Address n r → ZMod n) : Coeff n r :=
  (fun i => fwdDiff (axis i) q 0,
   fun i j => fwdDiff (axis i) q (axis j) - fwdDiff (axis i) q 0)

theorem walk {q : Address n r → ZMod n} (u : Degree 2 q) (L : List (Fin r)) :
    L.foldr (fun i s => advance (store q) s i) (0,0) =
      (position n L,q (position n L)-q 0) := by
  induction L with
  | nil => simp [position]
  | cons i L ih =>
    rw [List.foldr_cons,ih]
    have h : position n (i::L) = position n L+axis i := by simp [position,add_comm]
    rw [h]
    apply Prod.ext
    · rfl
    simp only [advance,store,← step u]
    simp only [fwdDiff]
    abel

theorem rebuild {q : Address n r → ZMod n} (u : Degree 2 q) (x : Address n r) :
    read (store q) x = q x - q 0 := by rw [read,walk u,endpoint]

end QIso.Correct

