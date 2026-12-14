import ST.Panel
namespace ST.Branch
open KSum Deal
variable {V : Type} [DecidableEq V]

def slots (xs : List (Reading V)) : Finset V := (xs.map Reading.key).toFinset

noncomputable def lookup (xs : List (Reading V)) (t : V) : Obs :=
  if h : ∃ e∈xs, e.key=t then h.choose.obs else ⟨1,0,0⟩

theorem mem_slots {x : Reading V} {xs : List (Reading V)} (h : x∈xs) : x.key ∈ slots xs :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)

theorem get_slot {t : V} {xs : List (Reading V)} (h : t∈slots xs) :
    ∃ x∈xs, x.key=t := List.mem_map.mp (List.mem_toFinset.mp h)

omit [DecidableEq V] in
theorem unique_key {X Y : Type} {a b : X} {f : X → Y} {l : List X}
    (h : (l.map f).Nodup) (ha : a∈l) (hb : b∈l) (e : f a = f b) : a=b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl|u <;> rcases List.mem_cons.mp hb with rfl|t
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨_,t,e.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨_,u,e⟩)).elim
    exact ih h.2 u t

theorem lookup_eq {x : Reading V} {xs : List (Reading V)}
    (nd : (xs.map Reading.key).Nodup) (h : x∈xs) : lookup xs x.key = x.obs := by
  have u : ∃ e∈xs, e.key=x.key := ⟨x,h,rfl⟩
  rw [lookup,dite_eq_left u]
  have e := unique_key nd u.choose_spec.1 h u.choose_spec.2
  rw [e]

theorem sum_slots {xs : List (Reading V)} (nd : (xs.map Reading.key).Nodup) (f : V → ℝ) :
    ∑ k ∈ slots xs, f k = (xs.map (fun x => f x.key)).sum := by
  induction xs with
  | nil => simp [slots]
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have h : x.key∉slots xs := fun k => nd.1 (List.mem_toFinset.mp k)
    rw [show slots (x::xs)=insert x.key (slots xs) by simp [slots],Finset.sum_insert h,
      ih nd.2,List.map_cons,List.sum_cons]

def ids (v w y z : V) : Role → V
  | .a => v
  | .b => w
  | .c => y
  | .e => z

noncomputable def install (v up : V) (l : Branch V) (p : ℝ) (r : Branch V) (q : ℝ)
    (i j : ℕ) : Mode V V :=
  let xs := sampleList l p r q
  ⟨ids v up l.root r.root, (l.guards i).toFinset ∪ (r.guards j).toFinset,
    3+i+j, slots xs,fun z => (lookup xs z).lane,fun z => (lookup xs z).lock i j⟩

structure Site (w : World V) (v up : V) (l : Branch V) (p : ℝ)
    (r : Branch V) (q : ℝ) (i j : ℕ) : Prop where
  env : Entry w (node v (.discount i j) l p r q) up none {up}
  incoming : (w.map up).pair.2 = l.anchor

variable {w : World V} {v u : V} {l r : Branch V} {p q : ℝ} {i j : ℕ}
    {x : Reading V} {z : V}

theorem area_iff : z ∈ (install v u l p r q i j).area ↔ z∈l.halo ∨ z∈r.halo := by
  change z∈slots (sampleList l p r q) ↔ _
  rw [slots,sample_keys,List.mem_toFinset,List.mem_append]

theorem left_slot (f : (node v (.discount i j) l p r q).Fresh)
    (h : x∈sampleList l p r q) (up : V) :
    (install v up l p r q i j).lane x.key = x.obs.lane ∧
    (install v up l p r q i j).floor x.key = x.obs.lock i j := by
  have e := lookup_eq (sample_nd f) h
  exact ⟨congrArg Obs.lane e,congrArg (fun z => z.lock i j) e⟩

namespace Site
variable (s : Site w v u l p r q i j)
include s

theorem left : Entry w l v none (insert v {u}) := s.env.left
theorem right : Entry w r v none {v} := s.env.right
theorem top : l.ready ∧ r.ready ∧ l.Fork ∧ i<4 ∧ j<4 := s.env.legal.2.2.2

theorem outer : (w.map u).pair.1 ∉ l.leaves ∪ r.leaves := by
  rcases s.env.touch u (Finset.mem_singleton_self _) with ⟨_,n⟩|⟨n,_⟩
  · exact (n (s.incoming.symm ▸ (Finset.mem_union_left r.leaves l.anchor_in))).elim
  exact n

theorem unique : Function.Injective (install v u l p r q i j).id := by
  have h := s.env.fresh
  have out : u ∉ (node v (.discount i j) l p r q).names :=
    Finset.disjoint_left.mp s.env.dis (Finset.mem_singleton_self _)
  rw [names,Finset.mem_insert,Finset.mem_union,not_or,not_or] at out
  have lc : l.root ≠ v := fun e => h.left (e ▸ l.root_in)
  have rc : r.root ≠ v := fun e => h.right (e ▸ r.root_in)
  have lr : l.root ≠ r.root :=
    fun e => Finset.disjoint_left.mp h.split l.root_in (e.symm ▸ r.root_in)
  have lu : l.root ≠ u := fun e => out.2.1 (e ▸ l.root_in)
  have ru : r.root ≠ u := fun e => out.2.2 (e ▸ r.root_in)
  change Function.Injective (ids v u l.root r.root)
  intro f1 f2
  cases f1 <;> cases f2 <;> simp [ids] <;> grind

theorem shape : Mode.Shape w.live (install v u l p r q i j) := by
  refine ⟨s.unique,s.env.used,s.env.incoming (Finset.mem_singleton_self _),s.left.fork s.top.2.2.1,
    ?_,?_,?_⟩
  · change (w.map u).pair.2 = (w.map v).pair.1
    rw [s.incoming,s.env.built.pair];rfl
  · change (w.map l.root).pair.1 = (w.map v).pair.1
    have e := s.left.built
    rw [s.env.built.pair]
    have k := s.top.2.2.1
    cases l with
    | leaf => contradiction
    | node => rw [root,e.pair]; rfl
  intro y
  change (w.map r.root).pair.1 = (w.map v).pair.2
  have e := s.right.built
  rw [s.env.built.pair]
  have k := in_fork ((s.right.inside _ r.root_in).mp y)
  cases r with
  | leaf => contradiction
  | node => rw [root,e.pair];rfl

theorem endpoints :
    (install v u l p r q i j).y w.live = l.anchor ∧
    (install v u l p r q i j).z w.live = r.anchor ∧
    (install v u l p r q i j).x w.live = l.alternate ∧
    ((install v u l p r q i j).id .e ∈ w.live.used →
      (install v u l p r q i j).tip w.live = r.alternate) := by
  change (w.map v).pair.1 = _ ∧ (w.map v).pair.2 = _ ∧ (w.map l.root).pair.2 = _ ∧
    (r.root ∈ w.links → (w.map r.root).pair.2 = _)
  rw [s.env.built.pair]
  refine ⟨rfl,rfl,?_,?_⟩
  · have e := s.left.built
    have k := s.top.2.2.1
    cases l with
    | leaf => contradiction
    | node => rw [root,e.pair];rfl
  intro y
  have e := s.right.built
  have k := in_fork ((s.right.inside _ r.root_in).mp y)
  cases r with
  | leaf => contradiction
  | node => rw [root,e.pair];rfl
end Site
end ST.Branch
