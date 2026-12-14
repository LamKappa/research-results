import EF.Play

/-! Packing the last point arrivals together with reserved items. Each
certificate partitions actual occurrences and attains the volume bound. -/
noncomputable section
namespace OBP.EF
open Multiset

def Full (n : ℕ) (s : Bin) := Pack n s ∧ vol s = n

theorem Full.nil : Full 0 0 := ⟨.nil,by simp⟩

theorem Full.add {n k : ℕ} {s b : Bin} (f : Full n s) (g : Full k b) :
    Full (n+k) (s+b) := ⟨f.1.combine g.1,by rw [vol_add,f.2,g.2,Nat.cast_add]⟩

theorem Full.single {s : Bin} {t : ℝ} (hc : Covers s t) (hv : vol s = 1) : Full 1 s :=
  ⟨by simpa using Pack.add (show Fits s from ⟨hv.le,t,hc⟩) Pack.nil, by simpa⟩

theorem Full.exact {xs : List Item} {n : ℕ} (h : Full n (xs : Bin)) (hv : Valid xs) :
    opt xs = n := by
  have lo := (opt_pack hv).volume
  rw [h.2] at lo
  exact le_antisymm (opt_le h.1) (by exact_mod_cast lo)

def Spans (t H : ℝ) (s : Bin) := ∀ x ∈ s, x.a ≤ t ∧ H ≤ x.d
def Uniform (t H y : ℝ) (n : ℕ) (s : Bin) :=
  s.card = n ∧ Spans t H s ∧ ∀ x ∈ s, x.s = y

theorem Uniform.zero (t H y : ℝ) : Uniform t H y 0 0 := by simp [Uniform,Spans]

theorem Uniform.join {t H y : ℝ} {s b : Bin} {n k : ℕ}
    (f : Uniform t H y n s) (g : Uniform t H y k b) :
    Uniform t H y (n+k) (s+b) := by
  refine ⟨by rw [card_add,f.1,g.1],?_,?_⟩
  · intro x hx; exact (mem_add.mp hx).elim (f.2.1 x) (g.2.1 x)
  · intro x hx; exact (mem_add.mp hx).elim (f.2.2 x) (g.2.2 x)

theorem Uniform.single {t H y : ℝ} {x : Item} (ht : x.a ≤ t) (hH : H ≤ x.d)
    (hy : x.s = y) : Uniform t H y 1 {x} := by simp [Uniform,Spans,ht,hH,hy]

theorem Uniform.repeat {t H y : ℝ} {x : Item} (ht : x.a ≤ t) (hH : H ≤ x.d)
    (hy : x.s = y) (n : ℕ) : Uniform t H y n (replicate n x) := by
  refine ⟨card_replicate ..,?_,?_⟩
  · intro z hz; rw [(mem_replicate.mp hz).2]; exact ⟨ht,hH⟩
  · intro z hz; rw [(mem_replicate.mp hz).2]; exact hy

theorem Uniform.volume {t H y : ℝ} {s : Bin} {n : ℕ} (h : Uniform t H y n s) :
    vol s = n*y := by
  have he : s.map Item.s = replicate n y := by
    rw [← h.1, ← card_map Item.s]
    apply eq_replicate_of_mem
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    exact h.2.2 x hx
  rw [vol,he,sum_replicate,nsmul_eq_mul]

theorem uniform_split {t H y : ℝ} {s : Bin} {n k : ℕ} (h : Uniform t H y (n+k) s) :
    ∃ a b : Bin, s = a+b ∧ Uniform t H y n a ∧ Uniform t H y k b := by
  induction n generalizing s with
  | zero =>
    rw [zero_add] at h
    exact ⟨0,s,by simp,.zero ..,h⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos_iff_exists_mem.mp (show 0 < s.card by rw [h.1]; omega)
    obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
    obtain ⟨hc,hs,hv⟩ := h
    rw [card_cons] at hc
    obtain ⟨⟨ht,hd⟩,hs⟩ := forall_mem_cons.mp hs
    obtain ⟨hy,hv⟩ := forall_mem_cons.mp hv
    obtain ⟨a,b,he,h1,h2⟩ := ih (s:=r) ⟨by omega,hs,hv⟩
    refine ⟨a+{x},b,?_,h1.join (.single ht hd hy),h2⟩
    rw [he,← singleton_add]
    ac_rfl

inductive Rows (t H c : ℝ) : ℕ → Bin → Prop where
  | nil : Rows t H c 0 0
  | cons {n b s} : Spans t H b → vol b = c → Rows t H c n s → Rows t H c (n+1) (b+s)

theorem Uniform.rows {t H y : ℝ} {s : Bin} {n k : ℕ} (h : Uniform t H y (n*k) s) :
    Rows t H (k*y) n s := by
  induction n generalizing s with
  | zero =>
    have he := h.1
    rw [zero_mul] at he
    rw [card_eq_zero.mp he]
    exact .nil
  | succ n ih =>
    rw [Nat.succ_mul,add_comm] at h
    obtain ⟨a,b,rfl,h1,h2⟩ := uniform_split h
    exact .cons h1.2.1 h1.volume (ih h2)

theorem Rows.join {t H c : ℝ} {n k : ℕ} {s b : Bin}
    (h : Rows t H c n s) (g : Rows t H c k b) : Rows t H c (n+k) (s+b) := by
  induction h with
  | nil => simpa
  | cons hs hv _ ih => simpa [Nat.succ_add,add_assoc] using Rows.cons hs hv ih

theorem Rows.overlay {t H c d : ℝ} {n : ℕ} {s b : Bin}
    (h : Rows t H c n s) (g : Rows t H d n b) : Rows t H (c+d) n (s+b) := by
  induction h generalizing b with
  | nil => cases g; simpa using (Rows.nil (t:=t) (H:=H) (c:=c+d))
  | @cons n a r ha hv _ ih =>
    cases g with
    | @cons _ b u hb hw tail =>
      rw [show a+r+(b+u) = a+b+(r+u) by ac_rfl]
      refine .cons ?_ (by rw [vol_add,hv,hw]) (ih tail)
      intro x hx; exact (mem_add.mp hx).elim (ha x) (hb x)

theorem Rows.finish {t H e : ℝ} {s p : Bin} {n : ℕ}
    (h : Rows t H (1-e) n s) (hc : p.card = n)
    (hp : ∀ x ∈ p, t ≤ x.a ∧ x.a ≤ H ∧ x.d = x.a ∧ x.s = e) :
    Full n (s+p) := by
  induction h generalizing p with
  | nil => rw [card_eq_zero.mp hc,add_zero]; exact .nil
  | @cons n b s hs hv _ ih =>
    obtain ⟨x,hx⟩ := card_pos_iff_exists_mem.mp (show 0 < p.card by omega)
    obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
    rw [card_cons] at hc
    obtain ⟨⟨ht,hu,hd,he⟩,hp⟩ := forall_mem_cons.mp hp
    have f : Full 1 (b+{x}) := by
      apply Full.single (t:=x.a)
      · intro y hy
        rcases mem_add.mp hy with hy|hy
        · exact ⟨(hs y hy).1.trans ht,hu.trans (hs y hy).2⟩
        rw [mem_singleton.mp hy]; exact ⟨le_rfl,hd.ge⟩
      rw [vol_add,vol_singleton,he,hv]; ring
    rw [← singleton_add,show b+s+({x}+r) = (s+r)+(b+{x}) by ac_rfl]
    exact (ih (by omega) hp).add f

theorem split_points {t H e : ℝ} (xs : List Item) (n : ℕ) (h : t+n ≤ H) :
    ∃ p : Bin, (points t e n xs : Bin) = (xs : Bin) + p ∧ p.card = n ∧
      ∀ x ∈ p, t ≤ x.a ∧ x.a ≤ H ∧ x.d=x.a ∧ x.s=e := by
  induction n with
  | zero => exact ⟨0,by simp [points]⟩
  | succ n ih =>
    push_cast at h
    obtain ⟨p,he,hc,hw⟩ := ih (by linarith)
    let x : Item := ⟨t+n,t+n,e⟩
    refine ⟨x ::ₘ p,?_,by simp [hc],forall_mem_cons.mpr ⟨?_,hw⟩⟩
    · change x ::ₘ (points t e n xs : Bin) = _
      rw [he,add_cons]
    · exact ⟨by simp [x],by dsimp [x]; linarith,rfl,rfl⟩

end OBP.EF
