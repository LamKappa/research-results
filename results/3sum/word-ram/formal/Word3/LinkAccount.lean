import Word3.LinkOrder

/-! A verified callback receives its actual one-based occurrence in a
register. Its charge and effect may depend on that occurrence. A separate
magnitude budget is decremented along the list, even for signed effects. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {V : Type} [AddCommMonoid V] (P : V → Store → Prop) (used : V → ℕ)
variable (c : Cursor) (body : Code)

def Apply (D : Device) (C N i : ℕ) (fee debit : ℕ) (effect : V) : Prop :=
  ∀ v m, Fits D.limit m → P v m → m c.pos = ((i+1:ℕ):ℤ) → m c.links = C →
    used v + debit ≤ D.limit →
    Achieves D body m fee fun y => P (v+effect) y ∧
      y c.pos = m c.pos ∧ y c.links = m c.links ∧
      (∀ j, C ≤ j → j < C+2*(N+1) → y j = m j)

theorem walk_sum (hc : Legal c C) (h : Slots D C N)
    (closed : ∀ v m n, P v m → apart c m n → P v n)
    (xs : List ℕ) (fee debit : ℕ → ℕ) (effect : ℕ → V)
    (consume : ∀ i ∈ xs, ∀ v, used (v + effect i) ≤ used v + debit i)
    (steps : ∀ i ∈ xs, i < N → Apply P used c body D C N i (fee i) (debit i) (effect i))
    (v : V) (fit : Fits D.limit m) (live : P v m)
    (room : used v + (xs.map debit).sum ≤ D.limit)
    (hl : m c.links = C) (hp : m c.pos = (head xs:ℤ))
    (chain : Chain C N m xs) :
    Achieves D (walk c body) m (cost fee xs) fun n =>
      P (v + (xs.map effect).sum) n ∧ n c.pos = 0 ∧ n c.links = C ∧ Fits D.limit n := by
  have hb := h.stop
  have hu := hc.posHigh
  have ha := hc.linksLow
  induction xs generalizing m v with
  | nil =>
    have hz : m c.pos = 0 := hp
    exact ⟨_,_,.stop (by omega) hz,le_rfl,by simpa using live,hz,hl,fit⟩
  | cons i xs ih =>
    obtain ⟨hi,_,hn,ht⟩ := chain
    change m c.pos = ((i+1:ℕ):ℤ) at hp
    rw [List.map_cons,List.sum_cons] at room
    obtain ⟨q,t1,r1,lt1,vq,pp,qq,hkeep⟩ :=
      steps i List.mem_cons_self hi v m fit live hp hl (by omega)
    have hnext : q (row C (i+1)+1) = head xs :=
      (hkeep _ (by unfold row;omega) (by unfold row;omega)).trans hn
    obtain ⟨y,t2,r2,lt2,py,fy⟩ := hop_run c hc h hi (qq.trans hl) (pp.trans hp)
      hnext (ptr_bound ht)
    have ly := (fy _ (by omega : 16 ≤ c.links) hc.distinct).trans (qq.trans hl)
    have cy : Chain C N y xs := (ht.frame hkeep).frame fun j hj _ =>
      fy j (by have := h.start;omega) (by omega)
    have bound : used (v+effect i)+(xs.map debit).sum ≤ D.limit :=
      (Nat.add_le_add_right (consume _ List.mem_cons_self v) _).trans (by omega)
    obtain ⟨z,t3,r3,lt3,vz,pz,lz,fz⟩ :=
      ih (fun i he => consume i (List.mem_cons_of_mem _ he))
        (fun i he => steps i (List.mem_cons_of_mem _ he)) (v+effect i)
        (r2.safe (r1.safe fit)) (closed _ _ _ vq fy) bound ly py cy
    rw [List.map_cons,List.sum_cons,←add_assoc]
    exact ⟨_,_,.next (by omega) (by omega) (.seq r1 r2) r3,
      by rw [cost];omega,vz,pz,lz,fz⟩

variable {A K : Type} [DecidableEq K] {q : Spec} {xs : Finset A}
    {cd : Codec K} {f : A → K} {item : ℕ → A}

def priced (d : ℕ) (xs : List A) (pay : A → ℕ) :=
  inspectTime d + 4 + (xs.map (fun a => pay a + 205)).sum

theorem gather (h : Opened q D t m) (fit : Fits D.limit m)
    (table : Rows q xs cd f item) (k : K) (key : m (q.a+6) = (cd.value k:ℤ))
    (stable : ∀ v, Stable q.a (P v)) (fee debit : A → ℕ) (effect : A → V)
    (consume : ∀ a ∈ xs, f a = k → ∀ v, used (v + effect a) ≤ used v + debit a)
    (steps : ∀ i, i < q.N → item i ∈ xs → f (item i) = k →
       Apply P used (cursor q.a) body D q.C q.N i (fee (item i)) (debit (item i)) (effect (item i)))
    (v : V) (live : P v m)
    (room : used v + ((Radix.search cd xs f k).items.map debit).sum ≤ D.limit) :
    Achieves D (enumerate q.a body) m
      (priced q.d (Radix.search cd xs f k).items fee) fun n =>
        P (v + ((Radix.search cd xs f k).items.map effect).sum) n ∧
        n (q.a+7) = 0 ∧ Fits D.limit n := by
  obtain ⟨y,t1,r1,h1,hy,op,fy,keep⟩ := inspect_run h fit key (table.valid k) false
  have hfee := table.price k fee
  rw [←table.sum k debit] at room
  obtain ⟨u,t2,r2,h2,hu,hp,_,fu⟩ :=
    walk_sum P used (cursor q.a) body h.room.cursor h.placed.slots
      (fun v m n hm he => stable v m n hm (fun j hj => he j (by omega)))
      (entries q.N q.code 0 (cd.value k)) (fun i => fee (item i)) (fun i => debit (item i))
      (fun i => effect (item i))
      (fun i he => consume _ (table.row_ok k he).2.1 (table.row_ok k he).2.2)
      (fun i he hi => steps i hi (table.row_ok k he).2.1 (table.row_ok k he).2.2)
      v fy (stable v _ _ live keep) room op.link hy (op.placed.index.chains _ (table.valid k))
  rw [table.sum k effect] at hu
  rw [hfee] at h2
  exact ⟨u,_,r1.seq r2,by unfold priced;omega,hu,hp,fu⟩

end Word3.Probe.Link
