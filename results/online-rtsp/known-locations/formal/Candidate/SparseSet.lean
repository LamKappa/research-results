import Candidate.HeavySeeds
namespace OnlineRTSP.Geo
open Network
variable {V : Type} (d : Space V)

def diameter (l : List V) :=
  ((Network.complete l).map (fare d)).foldr max 0

theorem diameter_bound {x y : V} {l : List V} (a : x ∈ l) (b : y ∈ l) :
    d.d x y ≤ diameter d l := by
  have r : d.d x y ∈ (Network.complete l).map (fare d) :=
    List.mem_map.mpr ⟨(x,y),in_complete.mpr ⟨a,b⟩,rfl⟩
  unfold diameter
  generalize (Network.complete l).map (fare d)=xs at r ⊢
  induction xs with
  | nil => contradiction
  | cons z xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp r with h|h
    · grind
    · have := ih h;grind

theorem diameter_nonneg (l : List V) : 0 ≤ diameter d l := by
  unfold diameter
  generalize (Network.complete l).map (fare d)=xs
  induction xs with
  | nil => exact Rat.le_refl
  | cons z xs ih => rw [List.foldr_cons];grind

theorem diameter_hits {l : List V} {u : V} (h : u ∈ l) :
    ∃ x ∈ l, ∃ y ∈ l, d.d x y=diameter d l := by
  suffices p : ∀ t : Graph V, Local l t →
      ∃ x ∈ l, ∃ y ∈ l, d.d x y=(t.map (fare d)).foldr max 0 by
    exact p (Network.complete l) (fun _ m => in_complete.mp m)
  intro t
  induction t with
  | nil => exact fun _ => ⟨u,h,u,h,d.diag u⟩
  | cons a t ih =>
    intro q
    obtain ⟨x,hx,y,hy,e⟩ := ih (fun v m => q v (.tail _ m))
    have r := q a (.head _)
    rw [List.map_cons,List.foldr_cons,Rat.max_def]
    split
    · exact ⟨x,hx,y,hy,e⟩
    · exact ⟨a.1,r.1,a.2,r.2,rfl⟩

theorem diameter_le {l : List V} {k : Rat} (h : 0 ≤ k) (bounds : ∀ x ∈ l, ∀ y ∈ l, d.d x y ≤ k) :
    diameter d l ≤ k := by
  cases l with
  | nil => exact h
  | cons a l =>
    obtain ⟨x,hx,y,hy,e⟩ := diameter_hits d (show a ∈ a::l from .head _)
    rw [←e];exact bounds _ hx _ hy

variable [DecidableEq V]
theorem subset_tree {l u : List V} {x : V}
    (nd : l.Nodup) (nu : u.Nodup) (inc : u ⊆ l) (a : x ∈ u) :
    treeCost d u x ≤ 2*treeCost d l x := by
  obtain ⟨ok,_,price⟩ := double_actual nd (inc a) (w:=fare d) d.symm
  have cover : u.erase x ⊆ twice l x (fare d) := by
    intro v m
    have e := ok.includes v (inc (List.mem_of_mem_erase m))
    exact (List.mem_cons.mp e).resolve_left (nu.mem_erase_iff.mp m).1
  obtain ⟨perm,bound⟩ := record_route d x x (nu.erase x) cover ok.ends
  have eq := (perm.cons x).trans (List.perm_cons_erase a).symm
  have m := tree_open d nu a eq.symm.subset eq.subset
  have p := d.pos (endpoint x (recordFirst (u.erase x) (twice l x (fare d)))) x
  rw [via_exact] at bound
  change length d x (twice l x (fare d))=2*treeCost d l x at price
  grind

def Light (S : List V) (K : Rat) :=
  ∀ l : List V, l.Nodup → l ⊆ S → ∀ u ∈ l, treeCost d l u ≤ K*diameter d l

def Sparse (S : List V) (selected : List (Ball V)) :=
  ∀ b ∈ selected, ∀ x ∈ S, ∀ y ∈ S,
    d.d b.1 x ≤ 5*b.2 → d.d b.1 y ≤ 5*b.2 → x=y

theorem skeleton_light {pool S : List V} {L : Rat} (nd : pool.Nodup) (sub : S ⊆ pool)
    (avoid : Sparse d S (seeds d pool L)) :
    Light d S (2*L) := by
  intro l nl le u m
  let r := diameter d l
  have p := diameter_nonneg d l
  by_cases z : r=0
  · have same : length d u l=0 := by
      suffices h : ∀ x ∈ l, ∀ v : List V, v ⊆ l → length d x v=0 from h u m _ (fun _ a => a)
      intro x h v
      induction v generalizing x with
      | nil => intro;exact empty_length ..
      | cons a v ih =>
        intro sub
        have w := sub (.head _)
        have b := diameter_bound d h w
        have := d.pos x a
        rw [next_length,ih a w (fun _ k => sub (.tail _ k))]
        unfold r at z;grind
    have y := tree_open d nl m (t:=l) (fun _ h => .tail u h)
      (by intro i h;rcases List.mem_cons.mp h with rfl|h;exact m;exact h)
    unfold r at z;rw [z,Rat.mul_zero];rw [same] at y;exact y
  have inc : l ⊆ region d (u,r) pool := fun _ k =>
    (in_region d _).mpr ⟨sub (le k),diameter_bound d m k⟩
  have cheap := subset_tree d (nd.filter _) nl inc m
  by_cases small : treeCost d (region d (u,r) pool) u ≤ L*r
  · rw [Rat.mul_assoc];exact Rat.le_trans cheap (Rat.mul_le_mul_of_nonneg_left small (by grind))
  obtain ⟨x,hx,y,hy,e⟩ := diameter_hits d m
  have pos : 0<r := by unfold r at *;grind
  obtain ⟨b,k,_,v⟩ := dominated d pool L u (sub (le m)) r x y (sub (le hx)) (sub (le hy)) e
    pos (Rat.not_le.mp small)
  have eq := avoid b k x (le hx) y (le hy) (v x (diameter_bound d m hx)) (v y (diameter_bound d m hy))
  have a : r=0 := by unfold r;rw [←e,eq,d.diag]
  contradiction

end OnlineRTSP.Geo
