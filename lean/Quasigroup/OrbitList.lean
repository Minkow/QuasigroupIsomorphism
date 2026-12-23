import Quasigroup.ShortList
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! A bounded coset search. Only generators, inversion, multiplication
and a Boolean subgroup test are used. Representatives describe the
left cosets tK, so a transition has label u⁻¹st. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short
universe u v
variable {G : Type u} [Group G]

def letters (S : List G) := S ++ S.map Inv.inv

def edges (S T : List G) := (letters S).flatMap (fun s => T.map (s * ·))

def next (test : G → Bool) (S T : List G) :=
  (edges S T).find? (fun x => !(T.any (fun t => test (t⁻¹*x))))

def grow (test : G → Bool) (S : List G) : ℕ → List G → List G
  | 0, T => T
  | n+1, T =>
    match next test S T with
    | none => T
    | some x => grow test S n (x::T)

def tour (test : G → Bool) (S : List G) (bound : ℕ) :=
  grow test S bound [1]

def pick (test : G → Bool) (T : List G) (x : G) :=
  (T.find? fun t => test (t⁻¹*x)).getD 1

def raw (test : G → Bool) (S T : List G) :=
  (edges S T).map fun x => (pick test T x)⁻¹*x

def Small (H K : Subgroup G) (b : ℕ) :=
  ∀ T : List G, (∀ x ∈ T, x ∈ H) → T.Pairwise (fun x t => t⁻¹*x ∉ K) → T.length ≤ b

theorem by_values {X : Type v} [Finite X] {H K : Subgroup G} {b : ℕ}
    (key : G → X) (size : Nat.card X ≤ b)
    (same : ∀ x ∈ H, ∀ t ∈ H, key x = key t → t⁻¹*x ∈ K) : Small H K b := by
  intro T sub sep
  letI := Fintype.ofFinite X
  have nd : (T.map key).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact sep.imp_of_mem (fun {x t} hx ht ne eq => ne (same x (sub x hx) t (sub t ht) eq))
  rw [Nat.card_eq_fintype_card] at size
  simpa only [List.length_map] using nd.length_le_card.trans size

theorem edge {S T : List G} (x : G) :
    x ∈ edges S T ↔ ∃ s ∈ letters S, ∃ t ∈ T, s*t = x := by
  simp only [edges,List.mem_flatMap,List.mem_map]

theorem edge_count (S T : List G) : (edges S T).length = 2*S.length*T.length := by
  have h (L : List G) :
      (L.flatMap (fun s => T.map (s * ·))).length = L.length * T.length := by
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.succ_mul,Nat.add_comm]
  rw [edges,h,letters,List.length_append,List.length_map,two_mul]

theorem raw_count (test : G → Bool) (S T : List G) :
    (raw test S T).length = 2*S.length*T.length := by rw [raw,List.length_map,edge_count]

theorem letters_mem {S : List G} {s : G} (h : s ∈ letters S) : s ∈ groupOf S := by
  rcases List.mem_append.mp h with h|h
  · exact Subgroup.subset_closure h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  exact (groupOf S).inv_mem (Subgroup.subset_closure ht)

end QIso.Schreier
