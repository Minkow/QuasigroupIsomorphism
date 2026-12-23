import Quasigroup.CatalogRows

/-! All eligible changes of basis occur among the output rows. Matching an arbitrary supplied change against a row and checking each menu is an exact test. -/
set_option autoImplicit false
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Numbering Numbering.Paper Cluster
open Shared (result)
variable {X : Type s} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
  {U : Type a} [AddCommGroup U] {V : Type b} [AddCommGroup V]
  (a : Ω → X ≃+ U) (b : Ω → Y ≃+ V)
  {p d T : ℕ} {η : ℝ}
  {F : Fin n → X →+ Y} {L : X →+ Y}
variable [Fact p.Prime] [Module (ZMod p) Y] [Module (ZMod p) V]
    [Fintype X] [DecidableEq Y]
    {M : List (X →+ Y)} {ks : List (ZMod p)} {R : ℕ}
attribute [local instance] Interpolate.homEq

variable (offer : (X →+ Y) → List (U →+ V)) (S : List (List (U →+ V)))
  (h : ∀ x, x ∈ ks) (w : matrixRows ks M r R offer = some S)

include w in
theorem matrix_rows :
    ∃ L, replay ks M r R offer = some L ∧ S = L.map (fun f => M.map f) := by
  rw [matrixRows_eq] at w
  exact Option.map_eq_some_iff.mp w |>.imp (fun _ v => ⟨v.1,v.2.symm⟩)

include h w

theorem rows_count (v : ∀ F ∈ M, (offer F).length ≤ 2^k) :
    S.length ≤ 2^(k*r) ∧ ∀ row ∈ S, row.length = M.length := by
  obtain ⟨L,b,rfl⟩ := matrix_rows offer S w
  rw [List.length_map]
  exact ⟨replay_count offer L h b v,fun row m => by
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp m
    exact List.length_map _⟩

theorem rows_cover (z : 1 ≤ R) (x : X ≃+ U) (y : Y ≃+ V)
    (v : ∀ F ∈ M, act x y F ∈ offer F) :
    M.map (act x y) ∈ S := by
  obtain ⟨L,b,rfl⟩ := matrix_rows offer S w
  obtain ⟨f,l,t⟩ := replay_cover offer L h z b x y v
  exact List.mem_map.mpr ⟨f,l,List.map_congr_left t⟩

theorem rows_exact (z : 1 ≤ R) (x : X ≃+ U) (y : Y ≃+ V) :
    M.map (act x y) ∈ S ∧
      List.Forall₂ (fun F G => G ∈ offer F) M (M.map (act x y)) ↔
    ∀ F ∈ M, act x y F ∈ offer F := by
  have l : List.Forall₂ (fun F G => G ∈ offer F) M (M.map (act x y)) ↔
      ∀ F ∈ M, act x y F ∈ offer F := by
    clear w
    induction M with
    | nil => simp
    | cons a M ih => simp only [List.map_cons,List.forall₂_cons,ih,List.forall_mem_cons]
  rw [l]
  exact and_iff_right_of_imp (rows_cover offer S h w z x y)

end QIso.Catalog

