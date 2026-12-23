import Candidate.PricesCombine

/-! D, section 7.1: the last merge witnesses both child bounds.
    A bucket remembers the actual original labels, not just their sum. -/
namespace OnlineRTSP.Batch
variable {α : Type}

inductive Block (α : Type)
  | blank
  | single (id : α)
  | join (first second : Block α)

def ids : Block α → List α
  | .blank => []
  | .single i => [i]
  | .join p q => ids p ++ ids q

def mass (w : α → Rat) (x : Block α) := sumOn (ids x) w

theorem merge_mass (w : α → Rat) (a b : Block α) :
    mass w (.join a b) = mass w a + mass w b := sum_append (ids a) (ids b) w

def separates (w : α → Rat) (x y : Block α) : Prop :=
  ∀ a b, x = .join a b → mass w a ≤ mass w y ∧ mass w b ≤ mass w y

def Safe (w : α → Rat) (l : List (Block α)) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, separates w x y

theorem zero_mass (w : α → Rat) : mass w .blank = 0 := rfl

theorem nonnegative {w : α → Rat} (nn : ∀ i, 0 ≤ w i) (b : Block α) :
    0 ≤ mass w b := sum_pos (fun x _ => nn x)

theorem inherited {w : α → Rat} {x y y' : Block α}
    (s : separates w x y) (h : mass w y ≤ mass w y') : separates w x y' := by
  intro a b eq
  exact ⟨Rat.le_trans (s _ _ eq).1 h, Rat.le_trans (s _ _ eq).2 h⟩

def sortB (w : α → Rat) (l : List (Block α)) :=
  l.mergeSort (fun a b => decide (mass w a ≤ mass w b))

theorem sorting (w : α → Rat) (l : List (Block α)) :
    (sortB w l).Perm l ∧ (sortB w l).Pairwise (fun a b => mass w a ≤ mass w b) := by
  refine ⟨List.mergeSort_perm ..,?_⟩
  have h := List.pairwise_mergeSort (le:=fun a b => decide (mass w a ≤ mass w b))
    (by intro a b c; simp only [decide_eq_true_eq];exact fun x y => Rat.le_trans x y)
    (by intro a b;simp;grind) l
  simpa [sortB] using h

theorem Safe.perm {w : α → Rat} {l u : List (Block α)}
    (h : Safe w l) (p : u.Perm l) : Safe w u :=
  fun x a y b => h x (p.mem_iff.mp a) y (p.mem_iff.mp b)

theorem merge_safe {w : α → Rat} (nn : ∀ i, 0 ≤ w i)
    {a b : Block α} {l : List (Block α)}
    (s : Safe w (a::b::l))
    (ord : (a::b::l).Pairwise (fun a b => mass w a ≤ mass w b)) :
    Safe w (.join a b::l) := by
  have ha := (List.pairwise_cons.mp ord).1
  have hb := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1
  have pa := nonnegative nn a
  have pb := nonnegative nn b
  have upa : mass w a ≤ mass w (.join a b) := by rw [merge_mass];grind
  have upb : mass w b ≤ mass w (.join a b) := by rw [merge_mass];grind
  intro x hx y hy
  rcases List.mem_cons.mp hx with rfl|x₀
  · intro p q eq
    cases eq
    rcases List.mem_cons.mp hy with rfl|v
    · exact ⟨upa,upb⟩
    · exact ⟨ha y (.tail _ v),hb y v⟩
  · have v := s x (.tail _ (.tail _ x₀))
    rcases List.mem_cons.mp hy with rfl|y₀
    · exact inherited (v a (List.mem_cons_self ..)) upa
    · exact v y (.tail _ (.tail _ y₀))

def unpack (l : List (Block α)) := (l.map ids).flatten

theorem unpack_perm {l u : List (Block α)} (p : l.Perm u) :
    (unpack l).Perm (unpack u) := (p.map ids).flatten

theorem unpack_merge (a b : Block α) (l : List (Block α)) :
    unpack (.join a b ::l) = unpack (a::b::l) := by simp [unpack,ids,List.append_assoc]

theorem mass_total (w : α → Rat) (l : List (Block α)) :
    sumOn l (mass w) = sumOn (unpack l) w := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    change mass w i + sumOn is (mass w) = sumOn (ids i ++ unpack is) w
    rw [ih,sum_append]
    rfl

def shrink (w : α → Rat) : Nat → List (Block α) → List (Block α)
  | 0,l => (sortB w l).reverse
  | k+1,l =>
    match sortB w l with
    | a::b::rest => shrink w k (.join a b::rest)
    | other => other.reverse

structure Packed (w : α → Rat) (blocks : List (Block α)) (labels : List α) : Prop where
  safe : Safe w blocks
  four : blocks.length=4
  sorted : blocks.Pairwise (fun a b => mass w b ≤ mass w a)
  original : (unpack blocks).Perm labels

theorem shrink_spec {w : α → Rat} (nn : ∀ i, 0 ≤ w i)
    {l : List (Block α)} {k : Nat} (h : l.length=k+4) (s : Safe w l) :
    Packed w (shrink w k l) (unpack l) := by
  induction k generalizing l with
  | zero =>
    obtain ⟨perm,ord⟩ := sorting w l
    have p := (List.reverse_perm _).trans perm
    rw [shrink]
    exact ⟨s.perm p,p.length_eq.trans h,List.pairwise_reverse.mpr ord,unpack_perm p⟩
  | succ k ih =>
    obtain ⟨perm,ord⟩ := sorting w l
    have sz := perm.length_eq.trans h
    have ss := s.perm perm
    have q := unpack_perm perm
    rw [shrink]
    cases hh : sortB w l with
    | nil => rw [hh] at sz; simp at sz
    | cons a rest =>
      cases rest with
      | nil => rw [hh] at sz; simp at sz
      | cons b rest =>
        rw [hh] at sz ord ss q
        have r := ih (l:=.join a b :: rest) (by simp only [List.length_cons] at *;omega)
          (merge_safe nn ss ord)
        rw [unpack_merge] at r
        exact ⟨r.safe,r.four,r.sorted,r.original.trans q⟩

def initial (l : List α) : List (Block α) :=
  l.map Block.single ++ List.replicate (4-l.length) Block.blank

def pack (w : α → Rat) (l : List α) := shrink w (l.length-4) (initial l)

theorem empty_unpack (k : Nat) : unpack (List.replicate k (Block.blank : Block α)) = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change ids Block.blank ++ unpack _ = _
    rw [ids,ih];rfl

theorem original_unpack (l : List α) : unpack (initial l) = l := by
  have a : ∀ xs : List α, unpack (xs.map Block.single) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i is ih =>
      change [i] ++ unpack (is.map Block.single) = _
      rw [ih];rfl
  have e := empty_unpack (α:=α) (4-l.length)
  unfold initial unpack
  rw [List.map_append,List.flatten_append]
  exact (congrArg₂Append (a l) e).trans (List.append_nil l)
where
  congrArg₂Append {a b c d : List α} (u : a=b) (v : c=d) :
      a++c=b++d := by rw [u,v]

theorem pack_spec (l : List α) {w : α → Rat} (nn : ∀ i, 0 ≤ w i) :
    Packed w (pack w l) l := by
  have len : (initial l).length = l.length-4+4 := by
    simp only [initial,List.length_append,List.length_map,List.length_replicate];omega
  have init : Safe w (initial l) := by
    intro x hx y hy a b eq
    subst x
    simp [initial,List.mem_map,List.mem_replicate] at hx
  have t := shrink_spec nn len init
  rw [original_unpack] at t
  exact t

theorem heavy_singleton {w : α → Rat} {l : List (Block α)} (nn : ∀ i, 0 ≤ w i)
    (s : Safe w l) {b m : Block α}
    (hb : b ∈ l) (hm : m ∈ l) (h : 2*mass w m < mass w b) :
    ∃ i, b = .single i := by
  cases b with
  | blank => have := nonnegative nn m;rw [zero_mass] at h;grind
  | single i => exact ⟨i,rfl⟩
  | join a c =>
    obtain ⟨ha,hb⟩ := s _ hb m hm a c rfl
    rw [merge_mass] at h;grind

end OnlineRTSP.Batch
