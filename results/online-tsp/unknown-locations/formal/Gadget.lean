import RowLift
namespace UnknownLocations.Reverse
open Lift
variable {A B : List Job} {k q : Nat} {idx : List Nat} {δ t : Rat} {y : Mark}

def labels (A : List Job) (k : Nat) := copies A (List.range k) false
def more (A : List Job) (k q : Nat) :=
  copies A ((List.range k).filter (lateGroup q)) true
def both (A : List Job) (k q : Nat) := labels A k ++ more A k q
def when (t : Rat) (j : Mark) := if j.leaf then t else 0

def serial (A : List Mark) (δ t : Rat) := stream root A (lifted δ) (when t)
def first (A : List Job) (k : Nat) (δ : Rat) := serial (labels A k) δ 0
def second (A : List Job) (k q : Nat) (δ t : Rat) := serial (both A k q) δ t

theorem tag {b : Bool} (h : y ∈ copies A idx b) :
    y.site ∈ A ∧ y.leaf = b ∧ y.group ∈ idx := by
  obtain ⟨i,h1,h2⟩ := List.mem_flatMap.mp h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h2
  exact ⟨hx,rfl,h1⟩

theorem clean (b : Bool) (d : idx.Nodup) (n : A.Nodup) :
    (copies A idx b).Nodup := by
  apply OnlineRTSP.nodup_flat d
  · intro i
    exact OnlineRTSP.nodup_map_injective n _ (by intro a b e; cases e; rfl)
  · intro i j u m v
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,_,h⟩ := List.mem_map.mp v
    cases h; rfl

theorem base_ne (M : Calendar A) : depot ∉ A := by
  intro h
  have := (M.rows.item h).1; simp [depot] at this

theorem marks_ok (M : Calendar A) (k q : Nat) :
    (root :: both A k q).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr
    ⟨clean _ List.nodup_range M.rows.ids.2,clean _ (List.nodup_range.filter _) M.rows.ids.2,?_⟩⟩
  · intro h
    rcases List.mem_append.mp h with v|v <;> exact base_ne M (tag v).1
  · intro i h j g e
    subst j
    exact Bool.false_ne_true ((tag h).2.1.symm.trans (tag g).2.1)

theorem old_ok (M : Calendar A) (k : Nat) : (root :: labels A k).Nodup :=
  (marks_ok M k 0).sublist ((List.sublist_append_left _ _).cons_cons _)

theorem ground (m : Calendar A) (hd : 0 ≤ δ) {Y : List Mark}
    (sub : ∀ j ∈ Y, j.site ∈ A) : Metric root Y (lifted δ) := by
  have mem (x) (hx : x ∈ root::Y) : x.site ∈ depot :: A := by
    rcases List.mem_cons.mp hx with e|e
    · subst x; simp [root]
    · exact .tail _ (sub _ e)
  have nn (x) (hx : x ∈ root::Y) : 0 ≤ rad x := m.valid _ (mem x hx) _ (.head _)
  have ft (x : Mark) : 0 ≤ fee δ x := by unfold fee; grind
  have nz (x) (hx : x ∈ root::Y) (y) (hy : y ∈ root::Y) : 0 ≤ lifted δ x y := by
    have := nn x hx;have := nn y hy;have := m.valid _ (mem x hx) _ (mem y hy)
    have := ft x;have := ft y
    unfold lifted baseDist;grind
  refine ⟨by intros; simp [lifted],?_,nz,?_⟩
  · intro x _ y _
    have := symm x.site y.site
    unfold lifted baseDist;grind
  · intro x hx y hy z hz
    by_cases e : x = z
    · subst z
      have := nz x hx y hy;have := nz y hy x hx
      rw [lifted,ite_eq_left rfl];grind
    by_cases f : x=y
    · subst y; simp [lifted,Rat.zero_add]
    by_cases g : y=z
    · subst z; simp [lifted,Rat.add_zero]
    have mx := mem x hx;have my := mem y hy;have mz := mem z hz
    have t1 := m.tri _ mx _ my _ mz
    have t2 := m.tri _ mx depot (.head _) _ mz
    have t3 := m.tri _ mx _ my depot (.head _)
    have t4 := m.tri _ mz _ my depot (.head _)
    have := symm z.site y.site;have := symm depot z.site
    have := ft y;have := nn y hy
    simp only [lifted,e,f,g,↓reduceIte,baseDist,rad]
    unfold rad at *
    grind

theorem members (h : y ∈ both A k q) : y.site ∈ A := by
  rcases List.mem_append.mp h with e|e <;> exact (tag e).1

theorem valid_both (M : Calendar A) (hd : 0 ≤ δ) (ht : 0 ≤ t) :
    Calendar (second A k q δ t) := by
  apply valid (ground M hd (fun _ m => members m)) (marks_ok M k q)
  · intro j _; unfold when;grind
  · apply List.pairwise_append.mpr
    have same {l : List Mark} {c : Rat} (h : ∀ j ∈ l, when t j = c) :
        l.Pairwise (fun a b => when t a ≤ when t b) :=
      (show l.Pairwise (fun _ _ => True) by induction l with | nil => exact .nil | cons a l ih => exact .cons (by simp) (ih (fun i m => h i (.tail _ m)))).imp_of_mem (fun a b _ => by rw [h _ a,h _ b];grind)
    exact ⟨same (c:=0) (fun _ u => by simp [when,(tag u).2.1]),
      same (c:=t) (fun _ u => by simp [when,(tag u).2.1]),
      fun i u j v => by simpa [when,(tag u).2.1,(tag v).2.1] using ht⟩

def news (A : List Job) (k q : Nat) (δ t : Rat) :=
  (more A k q).map (code root (both A k q) (lifted δ) (when t))

theorem unchanged : second A k q δ t = first A k δ ++ news A k q δ t := by
  unfold second serial first news both
  rw [prefix_eq]
  congr 1
  exact List.map_congr_left fun a h => by simp [code,when,(tag h).2.1]

theorem valid_old (M : Calendar A) (hd : 0 ≤ δ) : Calendar (first A k δ) := by
  have m := valid_both (q:=0) (k:=k) M hd (Rat.le_refl (a:=0))
  rw [unchanged] at m;exact Cost.calendar_prefix m

theorem oldtime (M : Calendar A) : Simultaneous (first A k δ) := by
  intro j hj
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp hj
  rw [dated (old_ok M k) h]; simp [when]

theorem newtime (M : Calendar A) : ∀ j ∈ news A k q δ t, j.time=t := by
  intro j hj
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp hj
  rw [dated (marks_ok M k q) (List.mem_append_right _ h)]
  simp [when,(tag h).2.1]
end UnknownLocations.Reverse
