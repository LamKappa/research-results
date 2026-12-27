import Candidate.Offline2087.Directions
namespace Offline2087.Distribution
open OnlineRTSP OnlineRTSP.Network

variable {A B : Type}
theorem unique_keys (l : List A) : ∃ keys : List A, keys.Nodup ∧ l ⊆ keys := by
  induction l with
  | nil => exact ⟨[],List.nodup_nil,fun _ m => m⟩
  | cons x l ih =>
    obtain ⟨k,n,s⟩ := ih
    by_cases p : x ∈ k
    · exact ⟨k,n,List.cons_subset.mpr ⟨p,s⟩⟩
    · exact ⟨x::k,List.nodup_cons.mpr ⟨p,n⟩,List.cons_subset.mpr ⟨.head _,fun _ m => .tail _ (s m)⟩⟩

theorem score_keys [DecidableEq B] (l : Table A) (f : A → List B) (q : B → Rat)
    {K : List B} (nd : K.Nodup) (fits : ∀ p ∈ l, (f p.1).Nodup ∧ f p.1 ⊆ K) :
    score l (fun v => sumOn (f v) q)=
      sumOn K (fun k => mass l (fun v => decide (k ∈ f v))*q k) := by
  have local_eq (a : A) (p : (f a).Nodup) (sub : f a ⊆ K) :
      sumOn (f a) q=sumOn K (fun k => if k ∈ f a then q k else 0) := by
    calc
      _ = sumOn (f a) (fun v => sumOn K (fun k => if v=k then q k else 0)) :=
        sumOn_congr _ (fun v m => (Payment.sum_one nd (sub m) q).symm)
      _ = _ := by
        rw [commute (f a) K (fun v k => if v=k then q k else 0)]
        apply sumOn_congr
        intro k _
        by_cases h : k ∈ f a
        · rw [ite_eq_left h]
          apply Eq.trans _ (Payment.sum_one p h (fun _ => q k))
          apply sumOn_congr;intro v _;grind
        · rw [ite_eq_right h]
          apply Eq.trans _ (all_zero (f a))
          apply sumOn_congr;intro v m;grind
  have one (u) (m : u ∈ l) :
      u.2*sumOn (f u.1) q=sumOn K (fun k => (if decide (k ∈ f u.1) then u.2 else 0)*q k) := by
    rw [local_eq _ (fits u m).1 (fits u m).2,←sum_left]
    apply sumOn_congr;intro k _;split <;> grind
  rw [score,sumOn_congr _ one,commute l K
    (fun u k => (if decide (k ∈ f u.1) then u.2 else 0)*q k)]
  apply sumOn_congr;intro k _
  exact sum_scale ..

theorem equal_price [DecidableEq A] {l m : Table A} (p : ∀ t, mass l t=mass m t)
    (f : A → Rat) : score l f=score m f := by
  obtain ⟨k,nd,sub⟩ := unique_keys ((l++m).map Prod.fst)
  have repr (u : Table A) (h : u ⊆ l++m) :
      score u f=sumOn k (fun a => mass u (fun v => decide (a ∈ [v]))*f a) := by
    have e := score_keys u (fun x => [x]) f nd (fun r i =>
      ⟨by simp,fun a m => (List.mem_singleton.mp m).symm ▸ sub (List.mem_map.mpr ⟨r,h i,rfl⟩)⟩)
    have g (x) : sumOn [x] f=f x := Rat.add_zero _
    simpa only [g] using e
  rw [repr l (List.subset_append_left ..),repr m (List.subset_append_right ..)]
  exact sumOn_congr _ (fun _ _ => by rw [p])

theorem mapped_score (l : Table A) (f : A → B) (q : B → Rat) :
    score (map f l) q=score l (fun x => q (f x)) := by rw [score,map,sum_map];rfl

theorem price_add (l : Table A) (f g : A → Rat) :
    score l (fun x => f x+g x)=score l f+score l g := by
  unfold score;simp only [Rat.mul_add,sumOn_add]
end Offline2087.Distribution
