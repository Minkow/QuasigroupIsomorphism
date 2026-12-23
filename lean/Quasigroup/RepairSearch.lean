import Quasigroup.RepairAnswer

/-! Search for offsets in a subgroup specified by generators. -/
set_option autoImplicit false
namespace QIso.Repair
open Short Glue Schreier
universe u v r w
variable {G : Type u} [Group G] {I : Type w} {R : Type r} [AddCommGroup R]
    [DecidableEq R] (N : Subgroup G) (err : G → I → R)
    (L : List I) (cap : ℕ) (S : List N) (member : G → List G → Bool)

def search (w : I → R) : State G :=
  Sims.push N.subtype (Equations.compute (fun n : N => err n.val) (AddMonoidHom.id _)
    L cap (fun g T => member g.val (T.map N.subtype)) S w)

def compute := restore (search N err L cap S member) err

variable (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
include ok

theorem size [Finite G] (w : I → R) {a : G} {T : List G}
    (e : search N err L cap S member w = some (a,T)) :
    2^T.length ≤ Nat.card N := by
  let τ := fun n : N => err n.val
  let m := fun g : N => fun D : List N => member g.val (D.map N.subtype)
  have h := Equations.output τ (AddMonoidHom.id _) L cap (Sims.member_subtype ok N) S w
  change Sims.push N.subtype (Equations.compute τ (AddMonoidHom.id _) L cap m S w) = _ at e
  match k : Equations.compute τ (AddMonoidHom.id _) L cap m S w with
  | none => rw [k] at e; contradiction
  | some (n,Y) =>
    rw [k] at e h
    change some (n.val,Y.map N.subtype) = some (a,T) at e
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rw [List.length_map]
    exact h

theorem order [Finite G] (w : I → R) (s : State G) {a : G} {T : List G}
    (input : compressed s) (e : compute N err L cap S member w s = some (a,T)) :
    2^T.length ≤ Nat.card G * Nat.card N := by
  match s with
  | none => contradiction
  | some (u,Y) =>
    match k : search N err L cap S member (w-err u) with
    | none => simp [compute,restore,k] at e
    | some (n,U) =>
      obtain ⟨V,h,l⟩ := length _ _ _ _ Y k
      rw [compute,h] at e
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      rw [l,pow_add]
      exact Nat.mul_le_mul input (size N err L cap S member ok _ k)

variable [Finite R] [DistribMulAction G (I → R)]

theorem correction (P : Gluing.Patch G (I → R)) (equal : P.error = err)
    (gen : groupOf S = ⊤) (all : ∀ i, i ∈ L) (bound : Nat.card R ≤ cap)
    (law : ∀ n ∈ N, ∀ g, err (n*g) = err n + err g) :
    P.Correction N (search N err L cap S member) := by
  intro z
  change (reply _).Correct (fun g => g ∈ N ∧ P.error g = z)
  rw [equal]
  exact Sims.push_subtype _ (fun g => err g = z)
    (Equations.correct (fun n : N => err n.val) (AddMonoidHom.id _) L cap
      (Sims.member_subtype ok N) (fun x y => law _ x.property y.val)
      Function.injective_id all bound gen z)

end QIso.Repair
