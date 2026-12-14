import ST.Walk
namespace ST.Branch
open Deal
variable {V : Type}

structure Reading (V : Type) where
  key : V
  obs : Obs

def beam (s : ℕ) : Branch V → ℕ → ℝ → List (Reading V)
  | .leaf v,h,p => [⟨v,h,s,p⟩]
  | .node v _ l a _ _,h,p => ⟨v,h,s,p⟩ :: beam s l (h+1) a

def wingList (s : ℕ) : Branch V → ℝ → List (Reading V)
  | .leaf v,p => [⟨v,1,s,p⟩]
  | .node v _ l a r b,p => ⟨v,1,s,p⟩ :: (beam s l 2 a ++ beam (s+2) r 2 b)

def sampleList (l : Branch V) (a : ℝ) (r : Branch V) (b : ℝ) :=
  wingList 0 l a ++ wingList 1 r b

variable {u v : V} {t l r : Branch V} {p q a b : ℝ} {s h : ℕ} {x : Reading V}
    {D : MapOn V} {bend : Option V}

theorem beam_keys (s : ℕ) (t : Branch V) (h p) :
    (beam s t h p).map Reading.key = t.trail := by
  induction t generalizing h p with
  | leaf => rfl
  | node _ _ _ _ _ _ il _ => simp only [beam,List.map_cons,il,trail]

theorem beam_obs (s : ℕ) (t : Branch V) (h p) :
    (beam s t h p).map Reading.obs = track s h (p::t.spine) := by
  induction t generalizing h p with
  | leaf => rfl
  | node _ _ _ _ _ _ il _ =>
    simp only [beam,List.map_cons,il,spine,track]

theorem wing_keys (s : ℕ) (t : Branch V) (p) :
    (wingList s t p).map Reading.key = t.halo := by
  cases t with
  | leaf => rfl
  | node => simp [wingList,halo,beam_keys]

theorem wing_obs (s : ℕ) (t : Branch V) (p) :
    (wingList s t p).map Reading.obs = (t.wing p).rows s := by
  cases t with
  | leaf => rfl
  | node => simp [wingList,wing,Wing.rows,beam_obs]

theorem sample_keys (l : Branch V) (a) (r : Branch V) (b) :
    (sampleList l a r b).map Reading.key = l.halo ++ r.halo := by
  simp [sampleList,wing_keys]
theorem sample_obs (l : Branch V) (a) (r : Branch V) (b) :
    (sampleList l a r b).map Reading.obs = (fan l a r b).rows := by
  simp [sampleList,wing_obs,fan,Fan.rows]

theorem beam_trail (h : x∈beam s t n p) : x.key ∈ t.trail := by
  rw [←beam_keys s t n p]
  exact List.mem_map_of_mem h
theorem wing_halo (h : x∈wingList s t p) : x.key ∈ t.halo := by
  rw [←wing_keys s t p]
  exact List.mem_map_of_mem h

theorem beam_shape (k : x∈beam s t h p) : x.obs.s=s ∧ h≤x.obs.h := by
  induction t generalizing h p with
  | leaf =>
    rw [beam,List.mem_singleton] at k
    subst x;exact ⟨rfl,le_rfl⟩
  | node v _ l a r b il _ =>
    rcases List.mem_cons.mp k with rfl|k
    · exact ⟨rfl,le_rfl⟩
    exact ⟨(il k).1,(Nat.le_succ _).trans (il k).2⟩

variable [DecidableEq V] {w : World V} {A : Finset V} {c : V → V → ℝ}
    {m : Mark}

theorem sample_nd (f : (node v m l a r b).Fresh) :
    ((sampleList l a r b).map Reading.key).Nodup := by
  rw [sample_keys,List.nodup_append]
  refine ⟨f.1.halo_nd,f.2.1.halo_nd,?_⟩
  intro i hi j hj eq; subst j
  exact Finset.disjoint_left.mp f.split (halo_in hi) (halo_in hj)

theorem beam_price (z : Built D t u bend) (k : t.Prices c) (e : p=c u t.root)
    (j : x∈beam s t h p) : x.obs.price = price D c x.key := by
  induction t generalizing u bend h p with
  | leaf v =>
    rw [beam,List.mem_singleton] at j
    subst x
    change p = c (D (leaf v).root).up (leaf v).root
    rw [z.up,e]
  | node v m l a r b il _ =>
    rcases List.mem_cons.mp j with rfl|j
    · change p = c (D v).up v
      rw [z.1];exact e
    exact il z.left k.2.2.1 k.1 j

theorem wing_price (z : Built D t u bend) (k : t.Prices c) (e : p=c u t.root)
    (j : x∈wingList s t p) : x.obs.price = price D c x.key := by
  cases t with
  | leaf => exact beam_price z k e (h:=1) (s:=s) j
  | node v m l a r b =>
    rcases List.mem_cons.mp j with rfl|j
    · change p=c (D v).up v;rw [z.1];exact e
    rcases List.mem_append.mp j with j|j
    · exact beam_price z.left k.2.2.1 k.1 j
    exact beam_price z.right k.2.2.2 k.2.1 j

theorem sample_price (z : Built D (node v m l a r b) u bend)
    (k : (node v m l a r b).Prices c) (j : x ∈ sampleList l a r b) :
    x.obs.price = price D c x.key := by
  rcases List.mem_append.mp j with j|j
  · exact wing_price z.left k.2.2.1 k.1 j
  exact wing_price z.right k.2.2.2 k.2.1 j

theorem Entry.beam (e : Entry w t u none A) (f : t.clear)
    (k : x∈Branch.beam s t h p) :
    ∃ n, x.obs.h=h+n ∧ n≤t.runners.length ∧
      w.on x.key = A ∪ (t.runners.take n).toFinset ∧
      (w.on x.key).card=A.card+n := by
  induction t generalizing u A h p with
  | leaf v =>
    rw [Branch.beam,List.mem_singleton] at k
    subst x
    exact ⟨0,rfl,Nat.zero_le _,by simpa [root] using e.raw_on,congrArg Finset.card e.raw_on⟩
  | node v m l a r b il _ =>
    obtain ⟨rfl,fl⟩ := f
    rcases List.mem_cons.mp k with rfl|k
    · exact ⟨0,rfl,Nat.zero_le _,by simpa [root] using e.raw_on,congrArg Finset.card e.raw_on⟩
    have q : Entry w l v none (insert v A) := e.left
    obtain ⟨n,eq,le,t,cnt⟩ := il q fl k
    have nv : v ∉ A := e.missing
    refine ⟨n+1,by omega,by simp [runners,le],?_,?_⟩
    · rw [t,runners,List.take_succ_cons,List.toFinset_cons]
      ext; simp
    rw [cnt,Finset.card_insert_of_notMem nv];omega

end ST.Branch
