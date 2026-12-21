import Word3.LinkQuery

/-! Traverse a physical list using only its stored next links. The
termination test is a null ID. Each callback is a genuine instruction
tree with a proof of its frame and its own execution bound. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

structure Cursor where
  links : ℕ
  pos : ℕ

structure Legal (c : Cursor) (C : ℕ) : Prop where
  linksLow : 18 ≤ c.links
  posLow : 18 ≤ c.pos
  linksHigh : c.links < C
  posHigh : c.pos < C
  distinct : c.links ≠ c.pos

def nextAddress (c : Cursor) :=
  Term.op .add (.op .add (.reg c.links) (.op .mul (num 2) (.reg c.pos))) (num 1)

def hop (c : Cursor) := tmp.assign c.pos (.mem (nextAddress c))

def apart (c : Cursor) (m n : Store) := ∀ q ≥ 16, q ≠ c.pos → n q = m q

theorem hop_run (c : Cursor) (hc : Legal c C) (h : Slots D C N) (hi : i < N)
    (hl : m c.links = C) (hp : m c.pos = ((i+1:ℕ):ℤ))
    (ha : m (row C (i+1)+1) = j) (hj : j ≤ N) :
    Achieves D (hop c) m 200 fun n => n c.pos = j ∧ apart c m n := by
  obtain ⟨a,b,u,v,e⟩ := hc
  have hn := h.bound
  obtain ⟨hlo,hhi⟩ := h.loc (i:=i+1) hi
  have hq : Good D m (nextAddress c) (row C (i+1)+1) := by
    have h0 := h.start
    have h1 := h.stop
    have h2 := h.width
    simp [Good,nextAddress,Term.val,Term.Ready,Term.External,Op.eval,num,hl,hp,row]
    omega
  have h0 := h.stop
  have hr := (hq.load (by omega) hhi (by omega) ha).move
    (by omega : c.pos < D.words) (by simp [nextAddress,tmp,Term.height,num,Temp.span];omega)
  apply (hr.le (by simp [nextAddress,num,Term.charge] : _ ≤ 200)).exec.imp
  intro n hf
  exact ⟨(hf _ (.inr (by omega : 16 ≤ c.pos))).trans (set_same ..),
    fun q hi he => (hf _ (.inr hi)).trans (set_ne _ _ he)⟩

def walk (c : Cursor) (body : Code) := Code.loop c.pos (.seq body (hop c))

def cost (pay : ℕ → ℕ) : List ℕ → ℕ
  | [] => 3
  | i::xs => pay i + 205 + cost pay xs

theorem cost_eq (pay : ℕ → ℕ) (xs : List ℕ) :
    cost pay xs = 3 + (xs.map (fun i => pay i + 205)).sum := by
  induction xs with
  | nil => simp [cost]
  | cons i xs ih => rw [cost,ih,List.map_cons,List.sum_cons];omega

theorem cost_uniform (p : ℕ) (xs : List ℕ) :
    cost (fun _ => p) xs = 3 + (p+205)*xs.length := by
  induction xs with
  | nil => simp [cost]
  | cons i xs ih => rw [cost,ih,List.length_cons,Nat.mul_succ];omega

variable {V : Type} (c : Cursor) (body : Code)
   (P : V → Store → Prop) (f : V → ℕ → V) (pay : ℕ → ℕ)

def Step (D : Device) (C N : ℕ) (i : ℕ) : Prop :=
  ∀ v m, Fits D.limit m → P v m → m c.pos = ((i+1:ℕ):ℤ) → m c.links = C →
    Achieves D body m (pay i) fun y =>
      P (f v i) y ∧ y c.pos = m c.pos ∧ y c.links = m c.links ∧
      (∀ j, C ≤ j → j < C+2*(N+1) → y j = m j)

theorem walk_run (hc : Legal c C) (h : Slots D C N)
    (closed : ∀ v m n, P v m → apart c m n → P v n)
    (xs : List ℕ) (steps : ∀ i ∈ xs, i < N → Step c body P f pay D C N i)
    (v : V) (fit : Fits D.limit m) (live : P v m) (hl : m c.links = C) (hp : m c.pos = (head xs:ℤ))
    (chain : Chain C N m xs) :
    Achieves D (walk c body) m (cost pay xs) fun n =>
      P (xs.foldl f v) n ∧ n c.pos = 0 ∧ n c.links = C := by
  have hb := h.stop
  have hu := hc.posHigh
  have ha := hc.linksLow
  induction xs generalizing m v with
  | nil =>
    have hz : m c.pos = 0 := hp
    exact ⟨_,_,.stop (by omega) hz,le_rfl,live,hz,hl⟩
  | cons i xs ih =>
    obtain ⟨hi,_,hn,ht⟩ := chain
    change m c.pos = ((i+1:ℕ):ℤ) at hp
    obtain ⟨q,t1,r1,lt1,vq,pp,qq,hkeep⟩ := steps i List.mem_cons_self hi v m fit live hp hl
    have hnext : q (row C (i+1)+1) = head xs :=
      (hkeep _ (by unfold row;omega) (by unfold row;omega)).trans hn
    obtain ⟨y,t2,r2,lt2,py,fy⟩ := hop_run c hc h hi (qq.trans hl) (pp.trans hp)
      hnext (ptr_bound ht)
    have ly := (fy _ (by omega : 16 ≤ c.links) hc.distinct).trans (qq.trans hl)
    have cy : Chain C N y xs := (ht.frame hkeep).frame fun j hj _ =>
      fy j (by have := h.start;omega) (by omega)
    obtain ⟨z,t3,r3,lt3,vz,pz,lz⟩ :=
      ih (fun i he => steps i (List.mem_cons_of_mem _ he)) (f v i)
        (r2.safe (r1.safe fit)) (closed _ _ _ vq fy) ly py cy
    exact ⟨_,_,.next (by omega) (by omega) (.seq r1 r2) r3,
      by rw [cost];omega,vz,pz,lz⟩

end Word3.Probe.Link
