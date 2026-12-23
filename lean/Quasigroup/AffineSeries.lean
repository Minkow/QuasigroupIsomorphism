import Quasigroup.AffineDigit

/-! Solve on a descending series, using arbitrary subgroup solvers
on its factors. The result can start from any previous exact answer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Calls
open Short Glue Schreier Tensor
universe u v w r
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
  [DistribMulAction G M] {A B : G → Prop} {n b : ℕ}

variable (F : ℕ → AddSubgroup M) (stable : ∀ j, InvariantUnder G (F j))
    (down : ∀ j, F (j+1) ≤ F j) (top : F 0 = ⊤) {e : ℕ}
    (solve : ∀ j, j < e → letI := Section.layerAct (stable (j+1)) (stable j)
      Solver G (Section.Layer (F (j+1)) (F j)))
    (P : Patch G M) (w : M) (initial : Result A n)

def walk : ∀ j, j ≤ e → Result (fun g => A g ∧ P.error g - w ∈ F j) (n+j)
  | 0, _ => initial.change (fun g => by
      rw [top]; exact ⟨fun a => a.1,fun a => ⟨a,AddSubgroup.mem_top _⟩⟩)
  | j+1, hj =>
    let d := walk j (Nat.le_of_succ_le hj)
    let r := next (stable (j+1)) (stable j) P w (solve j hj) d (fun _ t => t.2)
    r.change fun _ => ⟨fun a => ⟨⟨a.1,down j a.2⟩,a.2⟩,fun a => ⟨a.1.1,a.2⟩⟩

def series (bot : F e = ⊥) : Result (fun g => A g ∧ P.error g = w) (n+e) :=
  (walk F stable down top solve P w initial e le_rfl).change fun _ => by
    rw [bot,AddSubgroup.mem_bot,sub_eq_zero]

def each {K : Type w} (q : K → G → Prop) (cost : K → ℕ)
    (apply : ∀ k, ∀ {H : G → Prop} {l : ℕ}, Result H l →
      Result (fun g => H g ∧ q k g) (l+cost k)) {A : G → Prop} {n : ℕ} (d : Result A n) :
    (L : List K) → Result (fun g => A g ∧ ∀ k ∈ L, q k g) (n+(L.map cost).sum)
  | [] => d.change fun g => by simp
  | k::L =>
    let r := each q cost apply (apply k d) L
    (r.recount (by rw [List.map_cons,List.sum_cons,Nat.add_assoc])).change fun g => by
      simp only [List.forall_mem_cons,and_assoc]

def combine {K : Type w} (q : K → G → Prop) (cost : K → ℕ)
    (apply : ∀ k, ∀ {H : G → Prop} {l : ℕ}, Result H l →
      Result (fun g => H g ∧ q k g) (l+cost k))
    (d : Result (fun _ : G => True) 0) (L : List K) (all : ∀ k, k ∈ L) :
    Result (fun g => ∀ k, q k g) (L.map cost).sum :=
  ((each q cost apply d L).recount (Nat.zero_add _)).change fun _ =>
    ⟨fun a => ⟨trivial,fun k _ => a k⟩,fun a k => a.2 k (all k)⟩

end QIso.Gluing.Calls
