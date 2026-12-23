import Divide

namespace UnknownLocations.Checkpoint

def date (l : List Job) := (l.headD depot).time
structure Packet (l : List Job) : Prop where
  live : l ≠ []
  same : ∀ j ∈ l, j.time = date l

structure First where
  A : List Job
  cal : Calendar A
  one : Packet A

structure Second extends First where
  B : List Job
  all : Calendar (A++B)
  two : Packet B
  later : date A < date B

def few (l : List Job) := ∃ u v : Rat, ∀ j ∈ l, j.time = u ∨ j.time = v

theorem packets {l : List Job} (m : Calendar l) (h : few l) :
    l = [] ∨ (∃ f : First, l = f.A) ∨ (∃ g : Second, l = g.A++g.B) := by
  obtain ⟨u,v,c⟩ := h
  cases l with
  | nil => exact .inl rfl
  | cons x l =>
    have p : ∃ y z, l=y++z ∧ (∀ i ∈ y, i.time=x.time) ∧
        (∀ i ∈ z, x.time<i.time) := by
      have lo := (List.pairwise_cons.mp m.ordered).1
      have ord := (List.pairwise_cons.mp m.ordered).2
      clear m c
      induction l with
      | nil => exact ⟨[],[],by simp⟩
      | cons j l ih =>
        obtain ⟨hi,t⟩ := List.pairwise_cons.mp ord
        by_cases e : j.time=x.time
        · obtain ⟨y,z,r,a,b⟩ := ih (fun i h => lo i (.tail _ h)) t
          exact ⟨j::y,z,by rw [r,List.cons_append],by grind,b⟩
        · have low : x.time ≤ j.time := lo _ (.head _)
          refine ⟨[],j::l,rfl,by simp,?_⟩
          intro i hi'
          rcases List.mem_cons.mp hi' with q|q
          · grind
          · have : j.time ≤ i.time := hi _ q
            grind
    obtain ⟨y,z,r,a,b⟩ := p
    subst l
    rw [← List.cons_append] at m c ⊢
    have first : Packet (x::y) := ⟨by simp,by simp [date];exact a⟩
    cases z with
    | nil => exact .inr (.inl ⟨⟨x::y,Cost.calendar_prefix m,first⟩,List.append_nil _⟩)
    | cons j z =>
      have eq : ∀ i ∈ j::z, i.time=j.time := by
        intro i h
        have := c i (List.mem_append_right _ h)
        have := c x (List.mem_append_left _ (.head _))
        have := c j (List.mem_append_right _ (.head _))
        have := b j (.head _)
        have := b i h
        grind
      exact .inr (.inr ⟨⟨⟨_,Cost.calendar_prefix m,first⟩,_,m,
        ⟨by simp,eq⟩,b _ (.head _)⟩,rfl⟩)

namespace First
variable (f : First)

theorem noOrigin : depot ∉ f.A :=
  (List.nodup_cons.mp (Paper.nodup f.cal (List.Subset.refl _) f.cal.rows.ids.2)).1

def tour := plan f.cal (.head _) (List.Subset.refl _)
def h := walk depot f.tour
def halves := divide f.h f.tour
def front := f.halves.1
def rest := f.halves.2
def v := tip f.front
def pause := date f.A + 11*f.h/18
def home := f.pause + walk f.v f.rest

theorem price {l : List Job} (m : Calendar l) (sub : f.A ⊆ l) :
    f.tour.Perm f.A ∧ f.h ≤ OPT l - date f.A + OPT l/2 :=
  plan_spec f.cal (.head _) (List.Subset.refl _) f.cal.rows.ids.2 f.noOrigin
    f.one.live m sub (fun j hj => by rw [f.one.same j hj];exact Rat.le_refl)

theorem order : (f.front++f.rest).Perm f.A := by
  change (f.halves.1++f.halves.2).Perm f.A
  rw [halves,(joined _ _).1]
  exact (f.price f.cal (List.Subset.refl _)).1

theorem begin_sub : f.front ⊆ f.A := (List.subset_append_left _ _).trans f.order.subset
theorem end_sub : f.rest ⊆ f.A := (List.subset_append_right _ _).trans f.order.subset
theorem vertex : f.v ∈ depot::f.A :=
  List.cons_subset_cons depot f.begin_sub (tip_mem _)

theorem positive : 0 ≤ date f.A := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ f.one.live
  exact (f.one.same _ hj) ▸ f.cal.origin _ hj

theorem bounds :
    0 ≤ f.h ∧ date f.A ≤ f.pause ∧ date f.A + spent f.front ≤ f.pause ∧
    f.home ≤ date f.A + 3*f.h/2 := by
  have s := (f.price f.cal (List.Subset.refl _)).1.subset
  have n := (shortcut f.cal (List.nil_sublist f.tour) s (.head _)).1
  simp [walk,dist] at n
  change 0 ≤ f.h at n
  have b : f.h/9 ≤ spent f.front ∧ spent f.front ≤ 11*f.h/18 := cut f.cal s rfl
  have e : f.h = spent f.front + walk f.v f.rest := by
    rw [v,← split_price]
    exact congrArg (walk depot) (joined f.h f.tour).1.symm
  unfold home pause; grind

end First
namespace Second
variable (g : Second)
def required := g.rest ++ g.B

theorem order : (g.front ++ g.required).Perm (g.A++g.B) := by
  rw [required,←List.append_assoc]
  exact g.toFirst.order.append_right g.B

theorem needed : g.required ⊆ g.A++g.B := (List.subset_append_right ..).trans g.order.subset
theorem vertex : g.v ∈ depot::(g.A++g.B) :=
  List.cons_subset_cons depot (List.subset_append_left ..) g.toFirst.vertex

def reroute := plan g.all g.vertex g.needed

theorem changed :
    g.reroute.Perm g.required ∧
    walk g.v g.reroute ≤ OPT (g.A++g.B) - date g.A + OPT (g.A++g.B)/2 := by
  have nd := g.order.nodup_iff.mpr g.all.rows.ids.2
  have n := (List.nodup_append.mp nd)
  have skip : g.v ∉ g.required := by
    intro h
    rcases List.mem_cons.mp (tip_mem g.front) with e|e
    · have o := (List.nodup_cons.mp (Paper.nodup g.all (List.Subset.refl _) g.all.rows.ids.2)).1
      exact o (e ▸ g.needed h)
    · exact n.2.2 _ e _ h rfl
  refine plan_spec g.all g.vertex g.needed n.2.1 skip (by simp [g.one.live]) g.all
    (List.Subset.refl _) ?_
  intro j hj
  rcases List.mem_append.mp hj with e|e
  · rw [g.one.same _ e];exact Rat.le_refl
  · rw [g.two.same _ e]; exact Rat.le_of_lt g.later

theorem later_trip :
    (fallback g.B).Perm g.B ∧ walk depot (fallback g.B) ≤ 2*(OPT (g.A++g.B)-date g.B) := by
  obtain ⟨l,perm,b⟩ := (optimum (g.A++g.B)).1
  have sub : g.B ⊆ g.A++g.B := List.subset_append_right ..
  obtain ⟨y,req,sm,t⟩ := b.suffix g.two.live (sub.trans perm.symm.subset)
    (c:=date g.B) (fun j hj => by rw [g.two.same _ hj]; exact Rat.le_refl)
  obtain ⟨a,c⟩ := backup g.all sub (List.nodup_append.mp g.all.rows.ids.2).2.1
    (sm.trans perm.subset) req
  exact ⟨a,by grind⟩
end Second
end UnknownLocations.Checkpoint
