import StaticCore.TightSplit
namespace OnlineRTSP.Join
open Network

variable {I E : Type} [DecidableEq E]

def kernelVector (keys : List E) (tests : List I) (rows : I → E → Rat) (h : E → Rat) :=
  (∃ e ∈ keys, h e≠0) ∧ ∀ i ∈ tests, weight keys h (rows i)=0

def fillEntry (p : E) (v : Rat) (h : E → Rat) : E → Rat := fun e => if e=p then v else h e

theorem pop_filled {l : List E} {p : E} (nd : l.Nodup) (m : p ∈ l)
    (w h : E → Rat) (v : Rat) :
    weight l (fillEntry p v h) w=v*w p+weight (l.erase p) h w := by
  rw [pop_weight m]
  have t : weight (l.erase p) (fillEntry p v h) w=weight (l.erase p) h w := by
    apply sumOn_congr;intro i k
    simp only [fillEntry,gone nd m i k,ite_false]
  rw [t,fillEntry,ite_eq_left rfl]

omit [DecidableEq E] in
theorem lin_weight (l : List E) (h a b : E → Rat) (c : Rat) :
    weight l h (fun i => a i-c*b i) = weight l h a-c*weight l h b := by
  induction l with
  | nil => change (0:Rat)=0-c*0;grind
  | cons i l ih =>
    change h i*(a i-c*b i)+weight l h (fun e => a e-c*b e) =
      h i*a i+weight l h a-c*(h i*b i+weight l h b)
    rw [ih];grind

omit [DecidableEq E] in
theorem multiplier_shift {d : Rat} (u v : Rat) (_n : d≠0) :
    -u/d*v = -(v/d*u) := by simp only [Rat.div_def];grind

theorem eliminate {l : List E} {p : E} (nd : l.Nodup) (m : p ∈ l)
    (w h : E → Rat) (n : w p≠0) (f : E → Rat) :
    weight l (fillEntry p (-(weight (l.erase p) h w)/w p) h) f =
      weight (l.erase p) h (fun i => f i-f p/w p*w i) := by
  rw [pop_filled nd m,lin_weight,multiplier_shift _ _ n]
  grind

theorem room_kernel {l : List E} {r : List I} (nd : l.Nodup)
    (short : r.length < l.length) (a : I → E → Rat) :
    ∃ h, kernelVector l r a h := by
  classical
  induction r generalizing l a with
  | nil =>
    cases l with
    | nil => contradiction
    | cons i t => exact ⟨fun _ => 1,⟨i,.head _,by grind⟩,by simp⟩
  | cons j r ih =>
    rw [List.length_cons] at short
    by_cases n : ∃ p ∈ l, a j p ≠ 0
    · obtain ⟨p,m,f⟩ := n
      have e := (List.perm_cons_erase m).length_eq
      rw [List.length_cons] at e
      let u := fun k i => a k i-a k p/a j p*a j i
      obtain ⟨h,⟨y,w,t⟩,valid⟩ := ih (nd.erase p) (by omega) u
      let b := -(weight (l.erase p) h (a j))/a j p
      refine ⟨fillEntry p b h,⟨y,in_previous w,?_⟩,?_⟩
      · rw [fillEntry,ite_eq_right (gone nd m _ w)];exact t
      · intro i v
        rcases List.mem_cons.mp v with rfl|v
        · rw [pop_filled nd m]
          unfold b
          rw [Rat.div_mul_cancel f];grind
        · rw [show fillEntry p b h=fillEntry p (-(weight (l.erase p) h (a j))/a j p) h from rfl,
            eliminate nd m _ _ f (a i)]
          exact valid i v
    · obtain ⟨h,v,valid⟩ := ih nd (by omega) a
      refine ⟨h,v,?_⟩
      intro i mem
      rcases List.mem_cons.mp mem with rfl|mem
      · apply Eq.trans _ (all_zero l)
        apply sumOn_congr;intro i m
        have z : a _ i=0 := Classical.byContradiction fun e => n ⟨i,m,e⟩
        rw [z,Rat.mul_zero]
      · exact valid i mem

end OnlineRTSP.Join
