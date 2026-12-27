import Candidate.Offline2087.Labels

/-! The entries in this list are actual visits, each with a virtual clock.
The gap between two equal locations may contain a nonzero walk. -/
namespace Offline2087.Orbit
open OnlineRTSP OnlineRTSP.Network Circle

theorem times_sub (a b c : Rat) : a*(b-c)=a*b-a*c := by grind
abbrev VisitAt (V : Type) := V × Rat

variable {V : Type} (d : Space V) (ρ : Rat)
def list (b : Rat) (x : V) : List V → List (VisitAt V)
  | [] => [(x,b/ρ)]
  | v::l => (x,b/ρ)::list (b+d.d x v) v l

def inOrder (p q : VisitAt V) := ρ*p.2+d.d p.1 q.1 ≤ ρ*q.2
def lined (l : List (VisitAt V)) := l.Pairwise (inOrder d ρ)
structure CirclePath (H : Rat) (l : List (VisitAt V)) : Prop where
  pos : 0<ρ
  period : 0<H
  range : ∀ p ∈ l, 0 ≤ p.2 ∧ p.2≤H
  forward : lined d ρ l
  back : ∀ p ∈ l, ∀ q ∈ l, ρ*p.2+d.d p.1 q.1 ≤ ρ*(H+q.2)

theorem projection (l : List V) (x : V) (b : Rat) :
    (list d ρ b x l).map Prod.fst=x::l := by
  induction l generalizing x b with
  | nil => rfl
  | cons v l ih => rw [list,List.map_cons,ih]

variable {ρ}
theorem coverage (a : 0<ρ) (l : List V) (x y : V) (b : Rat) :
    lined d ρ (list d ρ b x l) ∧
    ∀ p ∈ list d ρ b x l, b+d.d x p.1 ≤ ρ*p.2 ∧ ρ*p.2+d.d p.1 y≤b+via d x y l := by
  have cancel (r : Rat) : ρ*(r/ρ)=r := by rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt a)]
  induction l generalizing x b with
  | nil =>
    refine ⟨List.pairwise_singleton ..,?_⟩
    intro p m;obtain rfl := List.mem_singleton.mp m
    simp only [cancel,d.diag,via_nil,Rat.add_zero];grind
  | cons v l ih =>
    obtain ⟨sorted,t⟩ := ih v (b+d.d x v)
    rw [list]
    constructor
    · refine List.pairwise_cons.mpr ⟨?_,sorted⟩
      intro p m
      have h := (t p m).1
      have := d.tri x v p.1
      simp only [inOrder,cancel];grind
    intro p m;rw [via_step]
    rcases List.mem_cons.mp m with rfl|k
    · have h := d.tri x v y
      have u := via_subsequence d v y (List.nil_sublist l)
      rw [via_nil] at u
      simp only [cancel,d.diag];grind
    · have q := t p k;have := d.tri x v p.1;grind

variable {d} {H : Rat} {l : List (VisitAt V)}
theorem circle (a : 0<ρ) (v : 0<H) (x : V) (w : List V) (e : ρ*H=via d x x w) :
    CirclePath d ρ H (list d ρ 0 x w) := by
  obtain ⟨f,r⟩ := coverage d a w x x 0
  refine ⟨a,v,?_,f,?_⟩
  · intro p m
    have t := r _ m
    have := d.pos x p.1;have := d.pos p.1 x
    exact ⟨Rat.le_of_mul_le_mul_left (by rw [Rat.mul_zero];grind) a,
      Rat.le_of_mul_le_mul_left (by rw [e];grind) a⟩
  · intro p m q k
    have b := (r _ m).2
    have c := (r _ k).1
    have := d.tri p.1 x q.1
    rw [Rat.mul_add];grind

def shift (H t : Rat) (p : VisitAt V) : VisitAt V := (p.1,wrap H p.2 t)
def crossing (H t : Rat) (p : VisitAt V) := decide (H ≤ p.2+t)
def rotate (H t : Rat) (l : List (VisitAt V)) :=
  ((l.filter (crossing H t))++l.filter (fun p => !crossing H t p)).map (shift H t)

theorem rotate_mem {p : VisitAt V} {t : Rat} :
    p ∈ rotate H t l ↔ ∃ q ∈ l, shift H t q=p := by
  simp only [rotate,List.mem_map,List.mem_append,List.mem_filter];grind

theorem rotate_range (k : CirclePath d ρ H l) {t : Rat} (a : 0≤t) (b : t<H)
    {p : VisitAt V} (m : p ∈ rotate H t l) : 0≤p.2 ∧ p.2<H := by
  obtain ⟨q,u,rfl⟩ := rotate_mem.mp m
  exact wrap_range (k.range _ u).1 (k.range _ u).2 a b

theorem rotate_lined (k : CirclePath d ρ H l) (t : Rat) : lined d ρ (rotate H t l) := by
  have tr (p : VisitAt V) : crossing H t p=true → (shift H t p).2=p.2+t-H := by
    simp only [crossing,shift,wrap,decide_eq_true_eq];grind
  have fa (p : VisitAt V) : (!crossing H t p)=true → (shift H t p).2=p.2+t := by
    simp only [crossing,shift,wrap];grind
  have local_ok (P : VisitAt V → Bool) (v : Rat)
      (h : ∀ p, P p=true → (shift H t p).2=p.2+t-v) :
      (l.filter P).Pairwise (fun a b => inOrder d ρ (shift H t a) (shift H t b)) := by
    apply (List.Pairwise.filter P k.forward).imp_of_mem
    intro x y mx my e
    unfold inOrder at *
    rw [h x (List.mem_filter.mp mx).2,h y (List.mem_filter.mp my).2]
    change ρ*(x.2+t-v)+d.d x.1 y.1 ≤ ρ*(y.2+t-v)
    rw [times_sub,times_sub,Rat.mul_add,Rat.mul_add];grind
  rw [lined,rotate,List.pairwise_map,List.pairwise_append]
  refine ⟨local_ok _ H tr,local_ok _ 0 (fun p m => by rw [fa _ m];grind),?_⟩
  intro p u q v
  obtain ⟨m,c⟩ := List.mem_filter.mp u
  obtain ⟨n,e⟩ := List.mem_filter.mp v
  have a := k.back p m q n
  unfold inOrder;rw [tr _ c,fa _ e]
  change ρ*(p.2+t-H)+d.d p.1 q.1 ≤ ρ*(q.2+t)
  rw [Rat.mul_add] at a
  rw [times_sub,Rat.mul_add,Rat.mul_add];grind
end Offline2087.Orbit
