import Word3.Traverse

namespace Word3.Trie
open Ram
variable {B d x p : Nat} {t u : Directory} {m n : Store} {D : Device} {ins : Bool}

def dataAddress := address (.reg 4) (num 2)

def get := Code.seq (query false) fetch
def put := Code.seq (query true) write
def add := Code.seq (query true)
  (tmp.store dataAddress (.op .add (.mem dataAddress) (.reg 5)))

theorem field_good (h : Header B t x p m) (ok : enough D B t.top) :
    Good D m dataAddress (field B (t.ptr p)) := by
  have := t.bound p
  obtain ⟨l,r,w⟩ := ok
  unfold past edge at r
  simp [Good,dataAddress,address,Term.Ready,Term.val,Term.External,Op.eval,num,h.node,h.base,field,edge]
  omega

structure Request (D : Device) (B : Nat) (t : Directory) (x d : Nat) (m : Store) : Prop where
  room : enough D B (t.top+d)
  tree : Holds B t m
  base : m 0 = B
  top : m 1 = t.top
  keyWord : m 2 = x
  depth : m 3 = d
  small : x ≤ D.limit
  valid : x < 2^d

def value (B d : Nat) (t : Directory) (m : Store) (x : Nat) := content B t m (key d x)

theorem Request.find (R : Request D B t x d m) (b : Bool) :
    tmp.Ends D (query b) m (71+1989*d) fun n => ∃ u, Found b B t d x m n u :=
  traverse b R.room R.tree R.base R.top R.keyWord R.depth R.small R.valid

theorem field_at (r : Request D B t x d m) (h : Found ins B t d x m n u) :
    dataAddress.val D.input n = (field B (u.ptr (key d x)):Int) ∧
    dataAddress.Ready D n 8 16 ∧
    SafeIndex D.words (dataAddress.val D.input n) ∧
    Term.External 8 16 (dataAddress.val D.input n).toNat ∧
    n (dataAddress.val D.input n).toNat = value B d t m x := by
  have ok := r.room.widen h.cap
  have q := field_good h.controls ok
  refine ⟨q.2,q.1,?_⟩
  rw [q.2,Int.toNat_natCast]
  exact ⟨⟨by omega,by rw [Int.toNat_natCast];exact ok.slot _ (u.bound _) (by decide)⟩,
    .inr (ok.lower _ _),h.data _⟩

theorem lookup (r : Request D B t x d m) (hs : (value B d t m x).natAbs ≤ D.limit) :
    tmp.Ends D get m (400+1989*d) fun y =>
      y 5 = value B d t m x ∧ y 0 = m 0 ∧ y 1 = m 1 ∧ ∀ i ≥ 6, y i = m i := by
  obtain ⟨n,h,u,f⟩ := r.find false
  obtain ⟨_,hr,hi,hv,he⟩ := field_at r f
  have hmem : (Term.mem dataAddress).Ready D n 8 16 := ⟨hr,hi,hv,by rw [he];exact hs⟩
  have hl := r.room.1
  have hh := r.room.2.1
  unfold past edge at hh
  have hw := tmp.assign_ok hmem (by simp [Temp.span,tmp,Term.height,dataAddress,address,num];omega)
    (i:=5) (by omega)
  apply ((h.seq hw).le (by simp [Term.charge,dataAddress,address,num];omega)).ends
  obtain ⟨rfl,q⟩ := f.absent rfl
  refine ⟨(set_same ..).trans he,?_,?_,?_⟩
  · exact (set_ne _ _ (by decide : 0 ≠ 5)).trans (f.controls.base.trans r.base.symm)
  · exact (set_ne _ _ (by decide : 1 ≠ 5)).trans (f.controls.top.trans r.top.symm)
  · exact fun i h => (set_ne _ _ (by omega)).trans (q i (by omega))

structure Changed (B d x : Nat) (t : Directory) (m : Store) (v : Int)
    (u : Directory) (y : Store) : Prop where
  base : y 0 = B
  top : y 1 = u.top
  cap : u.top ≤ t.top+d
  valid : Holds B u y
  update : ∀ z < 2^d, value B d u y z = if x=z then v else value B d t m z
  outer : Outer B (t.top+d) m y

theorem commit (r : Request D B t x d m) (f : Found true B t d x m n u) (v : Int) :
    Changed B d x t m v u (Ram.set n (field B (u.ptr (key d x))) v) := by
  have k := f.exists_node rfl
  obtain ⟨h,e⟩ := update f.valid k v
  have h1 := r.room.lower (u.ptr (key d x)) 2
  have h2 := u.bound (key d x)
  have h3 := f.cap
  refine ⟨(set_ne _ _ (by unfold field;omega : 0 ≠ field B (u.ptr (key d x)))).trans f.controls.base,
    (set_ne _ _ (by unfold field;omega : 1 ≠ field B (u.ptr (key d x)))).trans f.controls.top,
    h3,h,?_,?_⟩
  · intro z hz
    have eq : key d x = key d z ↔ x=z := ⟨key_inj r.valid hz,fun j => j ▸ rfl⟩
    unfold value
    rw [e,f.data]
    simp only [eq]
  · intro i hi
    have ne : i ≠ field B (u.ptr (key d x)) := by
      unfold Private past edge at hi;unfold field edge;omega
    exact (set_ne _ _ ne).trans (f.outer i hi)

theorem assign (r : Request D B t x d m) (h5 : (m 5).natAbs ≤ D.limit) :
    tmp.Ends D put m (420+1989*d) fun y => ∃ u, Changed B d x t m (m 5) u y := by
  obtain ⟨n,h,u,f⟩ := r.find true
  obtain ⟨ha,hr,hi,_,_⟩ := field_at r f
  have hl := r.room.1
  have hh := r.room.2.1
  unfold past edge at hh
  have he : n 5 = m 5 := f.outer 5 ⟨by decide,.inl (by omega)⟩
  have s5 : Term.Ready D n 8 16 (.reg 5) := ⟨by omega,.inl (by decide),by rwa [he]⟩
  have hz := tmp.store_ok hr s5
    (by simp [tmp,Temp.span,dataAddress,address,Term.height,num];omega) hi
  rw [ha,Int.toNat_natCast,Term.val,he] at hz
  exact ((h.seq hz).le (by simp [Term.charge,dataAddress,address,num];omega)).ends
    ⟨u,commit r f _⟩

theorem accumulate (r : Request D B t x d m) (h5 : (m 5).natAbs ≤ D.limit)
    (hs : (value B d t m x).natAbs ≤ D.limit)
    (sum : (value B d t m x + m 5).natAbs ≤ D.limit) :
    tmp.Ends D add m (640+1989*d)
      fun y => ∃ u, Changed B d x t m (value B d t m x + m 5) u y := by
  obtain ⟨n,h,u,f⟩ := r.find true
  obtain ⟨ha,hr,hi,hv,hval⟩ := field_at r f
  have hl := r.room.1
  have hh := r.room.2.1
  unfold past edge at hh
  have he : n 5 = m 5 := f.outer 5 ⟨by decide,.inl (by omega)⟩
  have s5 : Term.Ready D n 8 16 (.reg 5) := ⟨by omega,.inl (by decide),by rwa [he]⟩
  have hmem : (Term.mem dataAddress).Ready D n 8 16 := ⟨hr,hi,hv,by rw [hval];exact hs⟩
  have hsum : Term.Ready D n 8 16 (.op .add (.mem dataAddress) (.reg 5)) :=
    ⟨hmem,s5,by simp only [Op.eval,Term.val,hval,he,sum]⟩
  have hz := tmp.store_ok hr hsum
    (by simp [tmp,Temp.span,dataAddress,address,Term.height,num];omega) hi
  simp only [Term.val,Op.eval,hval,he] at hz
  rw [ha,Int.toNat_natCast] at hz
  exact ((h.seq hz).le (by simp [Term.charge,dataAddress,address,num];omega)).ends
    ⟨u,commit r f _⟩

end Word3.Trie
