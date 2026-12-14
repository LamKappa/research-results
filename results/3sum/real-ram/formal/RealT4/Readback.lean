import RealT4.Group
import RealT4.Indexing

noncomputable section
namespace RealT4.AP
open RealT4.Machine

abbrev Lookup := (ℕ × Limits × Machine.Tree ℤ) × Query
def address : Gate (Lookup × ℕ) ℕ :=
  let q : Gate (Lookup × ℕ) Query := .snd L
  let dm : Gate (Lookup × ℕ) Limits := .fst (.snd (.fst L))
  .nat .add (.nat .mul (.nat .add (.nat .mul (.nat .add q.fst q.fst) dm.fst) q.snd.snd)
      dm.snd) R

def itemP : Code (Lookup × ℕ) ℤ :=
  .seq (.gate (.pair (.pair (.fst (.fst L)) (.pair address (.snd (.snd (.fst L)))))
      (.diff (.lit 0) (.lit 0)))) Machine.Tree.fetchP

abbrev ReadEnv := ℕ × Limits × Machine.Tree ℤ
def bucketsP : Code (ReadEnv × Query) (List ℤ) :=
  .bind (.seq (.gate (.snd (.fst (.snd L)))) rangeP) (mapP itemP)

def jobsP : Code (GroupIn × Machine.Tree ℤ) (List (List ℤ)) :=
  .seq (.gate (.pair (.pair (.fst (.fst (.fst L))) (.pair (.fst (.snd (.fst L))) R))
      (.fst (.snd L)))) (mapP bucketsP)

def typedP : Code (GroupIn × List ℤ) (Machine.Tree ℤ) :=
  .seq (.gate (.pair (.fst (.fst (.fst L))) R)) indexP

def groupP : Code GroupIn (List (List ℤ)) :=
  .bind (.bind digitsP typedP) jobsP

variable {M h A D K b W : ℕ} {X : List Left} {Y : List Right} {Q : List Query}

def bag (D K A : ℕ) (X : List Left) (Y : List Right) (Q : List Query) :=
  (List.range (2*A*D*K)).map (coeff D K X Y Q)
def getAll (K : ℕ) (X : List Left) (Y : List Right) (Q : List Query) :=
  Q.map (fun q => (List.range K).map (answer X Y q))

theorem Ready.address_safe (s : Ready M h A D K b W X Y Q) (t : Machine.Tree ℤ)
    {q u} (hq : q ∈ Q) (hu : u < K) : address.safe M (((h,(D,K),t),q),u) := by
  have hh := (s.out_lt hq hu).le.trans s.span
  unfold whereAt place at hh
  have h₀ := Nat.le_mul_of_pos_right (2*q.1) s.pd
  have h₁ := Nat.le_mul_of_pos_right (2*q.1*D+q.2.2) s.pk
  simp only [address,Gate.safe,Gate.val,Arith.act,true_and]
  change (((q.1+q.1 ≤ M ∧ (q.1+q.1)*D ≤ M) ∧ (q.1+q.1)*D+q.2.2 ≤ M) ∧
    ((q.1+q.1)*D+q.2.2)*K ≤ M) ∧ ((q.1+q.1)*D+q.2.2)*K+u ≤ M
  rw [← two_mul]
  omega

theorem Ready.item_runs (s : Ready M h A D K b W X Y Q) {q u}
    (hq : q ∈ Q) (hu : u < K) :
    Runs M itemP (((h,(D,K),indexed h (bag D K A X Y Q)),q),u) (answer X Y q u)
      (125+h*100) := by
  let t := indexed h (bag D K A X Y Q)
  let j := whereAt D K q u
  have hj : j < 2*A*D*K := s.out_lt hq hu
  have hL : (bag D K A X Y Q).length = 2*A*D*K := by simp [bag]
  have hf : Machine.Tree.fetch h j t 0 = answer X Y q u := by
    change Machine.Tree.fetch h j (indexed h _) _ = _
    rw [indexed_at _ _ (hL.le.trans (s.span.trans s.full.le)) (hj.trans_eq hL.symm)]
    simp [bag,j,s.product Y hq hu]
  apply Runs.seq (y:=((h,j,t),0)) (a:=84) (b:=40+h*100)
  · refine .gate ?_ ?_ (by decide)
    · change ((h,((q.1+q.1)*D+q.2.2)*K+u,t),(0:ℤ)) = _
      rw [← two_mul]; rfl
    · have hv := s.address_safe t hq hu
      simp only [Gate.safe,true_and,and_true,Nat.zero_le] at *
      exact hv
  · rw [← hf]; exact Machine.Tree.fetchP_runs t 0 s.two s.depth (hj.le.trans s.span)
  · omega

def rowCost (h K : ℕ) := 60+K*(180+h*100)

theorem Ready.buckets_runs (s : Ready M h A D K b W X Y Q) (hK : K ≤ M) {q}
    (hq : q ∈ Q) :
    Runs M bucketsP ((h,(D,K),indexed h (bag D K A X Y Q)),q)
      ((List.range K).map (answer X Y q)) (rowCost h K) := by
  apply Runs.bind (y:=List.range K) (a:=22+22*K)
    (b:=20+(List.range K).length*(125+h*100+32))
  · exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 6)) (range_runs (n:=K) hK) (by omega)
  · exact map_runs _ (fun _ hu => s.item_runs hq (List.mem_range.mp hu))
  · rw [List.length_range]; unfold rowCost; nlinarith

theorem Ready.index_digits (s : Ready M h A D K b W X Y Q) (δ : ℝ) :
    Runs M typedP (instanceIn h (b+1) A D K δ Q Y X,bag D K A X Y Q)
      (indexed h (bag D K A X Y Q)) (32+(2*A*D*K)*(85+h*160)) := by
  have he : (bag D K A X Y Q).length = 2*A*D*K := by simp [bag]
  have hi := index_runs s.toSpec (bag D K A X Y Q) (he.le.trans s.span)
  rw [he] at hi
  exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 15)) hi (by omega)

theorem Ready.jobs_runs (s : Ready M h A D K b W X Y Q) (δ : ℝ) (hK : K ≤ M) :
    Runs M jobsP (instanceIn h (b+1) A D K δ Q Y X,indexed h (bag D K A X Y Q))
      (getAll K X Y Q) (60+Q.length*(rowCost h K+32)) := by
  apply Runs.seq (y:=((h,(D,K),indexed h (bag D K A X Y Q)),Q))
      (a:=39) (b:=20+Q.length*(rowCost h K+32))
  · exact .gate rfl (by simp [Gate.safe]) (by decide)
  · exact map_runs (f:=fun q => (List.range K).map (answer X Y q)) Q
      (fun _ hq => s.buckets_runs hK hq)
  · omega

def allCost (h b l K q y x : ℕ) := groupCost h b l q y x + (32+l*(85+h*160)) + 1 +
    (60+q*(rowCost h K+32)) + 1

theorem Ready.group_runs (s : Ready M h A D K b W X Y Q) {δ : ℝ} (hδ : 0 < δ)
    (hK : K ≤ M) :
    Runs M groupP (instanceIn h (b+1) A D K δ Q Y X) (getAll K X Y Q)
      (allCost h b (2*A*D*K) K Q.length Y.length X.length) :=
  Runs.bind (Runs.bind (s.digits_runs hδ) (s.index_digits δ) le_rfl) (s.jobs_runs δ hK) le_rfl

theorem allCost_linear (h b l K q y x : ℕ) :
    allCost h b l K q y x ≤ 2000 * (l+q+K*q+y+x+1)*(h+b+2) := by
  have hv := groupCost_linear h b l q y x
  unfold allCost rowCost
  nlinarith [Nat.zero_le (K*q*b), Nat.zero_le (K*q*h), Nat.zero_le (K*q)]

end RealT4.AP
