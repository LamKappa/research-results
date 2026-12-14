import EF.Separation

noncomputable section
namespace OBP.EF
open Multiset

/-- The half-open intervals (p b, d b] are disjoint inside [0,M].
Only positive portions need to be counted. -/
theorem disjoint_sum {α : Type} (p d : α → ℝ) (l : List α) (M : ℝ)
    (h0 : 0 ≤ M) (hp : ∀ b ∈ l, 0 ≤ p b)
    (hd : ∀ b ∈ l, p b < d b → d b ≤ M)
    (hs : l.Pairwise (fun b c => min (d b) (d c) ≤ max (p b) (p c))) :
    (l.map (fun b => max 0 (d b - p b))).sum ≤ M := by
  classical
  suffices ∀ n : ℕ, l.length ≤ n →
      (l.map (fun b => max 0 (d b - p b))).sum ≤ M from this l.length le_rfl
  intro n
  induction n generalizing M l with
  | zero =>
    intro h
    have he : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa [he]
  | succ n ih =>
    intro h
    by_cases he : l = []
    · simpa [he]
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil l he
    obtain ⟨x,hx,hm⟩ := l.toFinset.exists_max_image d ⟨a,by simpa⟩
    have perm := List.perm_cons_erase (List.mem_toFinset.mp hx)
    rw [(perm.map _).sum_eq,List.map_cons,List.sum_cons]
    have hs' := (perm.pairwise_iff (fun {i j} h => by
      rw [min_comm (d j),max_comm (p j)]; exact h)).mp hs
    have len := perm.length_eq
    rw [List.length_cons] at len
    have hlen : (l.erase x).length ≤ n := by omega
    have mem (b : α) (hb : b ∈ l.erase x) : b ∈ l :=
      perm.mem_iff.mpr (List.mem_cons_of_mem x hb)
    have hp' : ∀ b ∈ l.erase x, 0 ≤ p b := fun b hb => hp b (mem b hb)
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp hs'
    by_cases hpos : p x < d x
    · have small : ∀ b ∈ l.erase x, p b < d b → d b ≤ p x := by
        intro b hb hbd
        have ma := hm b (List.mem_toFinset.mpr (mem b hb))
        have sc := sep b hb
        rw [min_eq_right ma] at sc
        exact (le_max_iff.mp sc).resolve_right hbd.not_ge
      have hx' := List.mem_toFinset.mp hx
      have rest := ih _ (p x) (hp x hx') hp' small tail hlen
      rw [max_eq_right (sub_nonneg.mpr hpos.le)]
      linarith [hd x hx' hpos]
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hpos)),zero_add]
    exact ih _ M h0 hp' (fun b hb => hd b (mem b hb)) tail hlen

open Classical in
def atTime (T : List ℝ) (t : ℝ) (b : Bin) : ℝ :=
  if Group T t b then due b else 0

def gap (T : List ℝ) (u : Item → ℝ) (t : ℝ) (b : Bin) :=
  max 0 (atTime T t b - paid u b)

variable {bs : List Bin} {T : List ℝ} {h : ℝ → ℝ} {u : Item → ℝ}

theorem group_sum (pair : bs.Pairwise Pair) (hr : Rate bs h)
    (hu : Cheap T h u) (hp : Pos bs.sum) (ha : Avail T bs.sum) (t : ℝ) :
    (bs.map (gap T u t)).sum ≤ 3-4*h t := by
  classical
  have nonneg (b : Bin) (hb : b ∈ bs) :=
    paid_nonneg (hp.sub (within hb)) (ha.sub (within hb)) hr hu
  apply disjoint_sum (paid u) (atTime T t) bs _ (by linarith [(hr t).2.1]) nonneg
  · intro b hb _
    unfold atTime
    split
    · next hg => unfold due; linarith [(hr t).2.2.1 b hb hg.1]
    · linarith [(hr t).2.1]
  apply pair.imp_of_mem
  intro b c hb hc pp
  by_cases bg : Group T t b
  · by_cases cg : Group T t c
    · simpa [atTime,bg,cg] using separate pair hr hu hp ha hb hc pp bg cg
    exact min_le_of_right_le (le_max_of_le_right (by simpa [atTime,cg] using nonneg c hc))
  exact min_le_of_left_le (le_max_of_le_left (by simpa [atTime,bg] using nonneg b hb))

theorem split_charge (bs : List Bin) (T : List ℝ) (u : Item → ℝ)
    (ha : Avail T bs.sum) (hn : ∀ b ∈ bs, b ≠ 0) :
    3*(bs.length : ℝ) ≤ 4*vol bs.sum + paid u bs.sum +
      (T.map (fun t => (bs.map (gap T u t)).sum)).sum := by
  classical
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.sum_cons] at ha
    obtain ⟨ht,hn⟩ := List.forall_mem_cons.mp hn
    have rest := ih (ha.sub (le_add_left _ _)) hn
    obtain ⟨t,hm,hg⟩ := grouped (ha.sub (le_add_right _ _)) ht
    have bound : due b - paid u b ≤ (T.map (fun r => gap T u r b)).sum := by
      refine le_trans (b := gap T u t b) ?_ (List.single_le_sum ?_ _ ?_)
      · simp [gap,atTime,hg]
      · intro z hz
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
        exact le_max_left _ _
      exact List.mem_map.mpr ⟨t,hm,rfl⟩
    unfold due at bound
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.sum_cons,
      vol_add,paid_add,List.map_cons,List.sum_map_add]
    linarith

theorem upper : Upper := by
  intro A he xs hv
  obtain ⟨T,pl,hn⟩ := plan_of_pack (opt_pack hv)
  have hp := pos_of_valid hv
  have eq := A.contents hv
  have pos : Pos (A.run xs).sum := eq.symm ▸ hp
  have av : Avail T (A.run xs).sum := eq.symm ▸ pl.avail
  obtain ⟨h,hr⟩ := rate_exists pos
  obtain ⟨u,hu⟩ := cheap_exists T h
  have hc := pl.cost hp hr hu (fun _ hm => hm)
  have hb := split_charge (A.run xs) T u av (fun b h => (A.good hv _ h).1)
  have groups := List.sum_le_sum (l:=T)
    (f := fun t => ((A.run xs).map (gap T u t)).sum) (g := fun t => 3-4*h t)
    (fun t _ => group_sum (history A he hv) hr hu pos av t)
  rw [eq] at hb
  rw [hn] at hc
  unfold cost
  linarith only [hc,hb,groups]

end OBP.EF
