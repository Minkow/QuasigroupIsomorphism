import Quasigroup.ChartLeaf
import Quasigroup.Words

/-! A path records the initial auxiliary point of each edge, followed
by its letter. The closing endpoint is supplied separately. -/
set_option autoImplicit false
namespace QIso.Geometry.Walk
open Finset Term
universe u
variable {A : Type u}

def verts (l : List (A × A)) := l.map Prod.fst
def letters (l : List (A × A)) := l.map Prod.snd
def entry : List (A × A) → A → A
  | [], b => b
  | (a,_)::_, _ => a

@[simp] theorem verts_cons (a v : A) (l : List (A × A)) :
    verts ((a,v)::l) = a :: verts l := rfl
@[simp] theorem letters_cons (a v : A) (l : List (A × A)) :
    letters ((a,v)::l) = v :: letters l := rfl
@[simp] theorem verts_nil : verts ([] : List (A × A)) = [] := rfl
@[simp] theorem letters_nil : letters ([] : List (A × A)) = [] := rfl
@[simp] theorem len_verts (l : List (A × A)) : (verts l).length = l.length := List.length_map _
@[simp] theorem len_letters (l : List (A × A)) : (letters l).length = l.length := List.length_map _
@[simp] theorem verts_append (l k : List (A × A)) :
    verts (l ++ k) = verts l ++ verts k := List.map_append
@[simp] theorem letters_append (l k : List (A × A)) :
    letters (l ++ k) = letters l ++ letters k := List.map_append

theorem pair_up (x y : List A) (len : x.length = y.length) :
    ∃ l : List (A × A), verts l = x ∧ letters l = y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => simp at len
  | cons a x ih =>
    cases y with
    | nil => simp at len
    | cons b y =>
      obtain ⟨l,e,f⟩ := ih y (by simpa using len)
      exact ⟨(a,b)::l,by rw [verts_cons,e],by rw [letters_cons,f]⟩

theorem entry_append (l k : List (A × A)) (b : A) :
    entry (l ++ k) b = entry l (entry k b) := by cases l <;> rfl

variable [DecidableEq A] {S : Finset A} {l k : List (A × A)} {a b v : A}

def walk : List (A × A) → A → Finset (Term A)
  | [], _ => ∅
  | (a,v)::l, b => insert (edge a (entry l b) v) (walk l b)

theorem walk_append (l k : List (A × A)) (b : A) :
    walk (l ++ k) b = walk l (entry k b) ∪ walk k b := by
  induction l with
  | nil => simp [walk]
  | cons x l ih =>
    obtain ⟨a,v⟩ := x
    rw [List.cons_append,walk,walk,entry_append,ih,insert_union]

theorem entry_mem (vs : (verts l).toFinset ⊆ S) (hb : b ∈ S) : entry l b ∈ S := by
  cases l with
  | nil => exact hb
  | cons x l =>
    obtain ⟨a,v⟩ := x
    exact vs (by simp [entry])

theorem uses (vs : (verts l).toFinset ⊆ S) (ls : (letters l).toFinset ⊆ S)
    (hb : b ∈ S) : ∀ t ∈ walk l b, Uses S t := by
  induction l with
  | nil => simp [walk]
  | cons x l ih =>
    obtain ⟨a,v⟩ := x
    rw [verts_cons,List.toFinset_cons,insert_subset_iff] at vs
    rw [letters_cons,List.toFinset_cons,insert_subset_iff] at ls
    intro t ht
    rcases mem_insert.mp ht with rfl|q
    · exact ⟨vs.1,entry_mem vs.2 hb,ls.1⟩
    · exact ih vs.2 ls.2 t q

theorem origin {c : A} (h : edge a b v ∈ walk l c) : a ∈ verts l := by
  induction l with
  | nil => simp [walk] at h
  | cons x l ih =>
    obtain ⟨x,w⟩ := x
    rcases mem_insert.mp h with eq|ht
    · cases eq
      simp
    · exact List.mem_cons_of_mem _ (ih ht)

variable {R : Rank A}

theorem notmem (h : R.Adds S (a :: verts l)) (v b c : A) :
    edge a b v ∉ walk l c := by
  intro bad
  exact h.out (mem_union_left _ (List.mem_toFinset.mpr (origin bad)))

theorem size (h : R.Adds S (verts l)) (b : A) : (walk l b).card = l.length := by
  induction l with
  | nil => simp [walk]
  | cons x l ih =>
    obtain ⟨a,v⟩ := x
    rw [verts_cons] at h
    rw [walk,card_insert_of_notMem (notmem h _ _ _),ih h.drop,List.length_cons]

variable [Zero A]
def cycle (l : List (A × A)) := walk l (entry l 0)
theorem cycle_rot (l k : List (A × A)) : cycle (l ++ k) = cycle (k ++ l) := by
  cases l with
  | nil => simp
  | cons x l =>
    cases k with
    | nil => simp
    | cons y k =>
      unfold cycle
      rw [walk_append,walk_append,union_comm]
      rfl

theorem gap {l : List (A × A)} {v : A} :
    cycle ((a,v)::l) = insert (edge a (entry l a) v) (walk l a) := rfl

variable [InvolutiveNeg A] (P : Atlas A)

def Good (P : Atlas A) (l : List (A × A)) :=
  P.points.Adds (letters l).toFinset (verts l)

def Dep (P : Atlas A) (l : List (A × A)) :=
  l = [] ∨ P.R.r (cycle l) < l.length

theorem good_rot (l k : List (A × A)) : Good P (l ++ k) ↔ Good P (k ++ l) := by
  simp only [Good,letters_append,List.toFinset_append,verts_append]
  rw [union_comm]
  exact ⟨Rank.Adds.swap,Rank.Adds.swap⟩

theorem dep_rot (l k : List (A × A)) : Dep P (l ++ k) ↔ Dep P (k ++ l) := by
  simp only [Dep,cycle_rot l k,List.length_append,add_comm l.length,List.append_eq_nil_iff]
  rw [and_comm]

end QIso.Geometry.Walk
