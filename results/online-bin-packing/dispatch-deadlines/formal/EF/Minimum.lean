import EF.LowStock
import EF.ThreeBound

noncomputable section
namespace OBP.EF.Binary
open Multiset
namespace Low

theorem arrange {m u H : ℝ} {a b c d : Bin} (hm : m ≤ u)
    (ha : Uniform m H (1/1000) (1998*667-999*89) a)
    (hb : Uniform u H (335/1000) (1998*2) b)
    (hc : Uniform u H (320/1000) (999*2) c)
    (hd : Uniform u H (370/1000) (999*2) d) :
    Rows u H (1-1/1000) 3965 (b+c+d+a) := by
  have au : Uniform u H (1/1000) (1998*329 + (666*39 + (999*259 + 302*999))) a :=
    ⟨ha.1,fun x hx => ⟨(ha.2.1 x hx).1.trans hm,(ha.2.1 x hx).2⟩,ha.2.2⟩
  obtain ⟨i,r,rfl,hi,hr⟩ := uniform_split au
  obtain ⟨j,r',rfl,hj,hr'⟩ := uniform_split hr
  obtain ⟨l,z,rfl,hl,hz⟩ := uniform_split hr'
  have hc' : Uniform u H (320/1000) (666*3) c := hc
  have row1 := hb.rows.overlay hi.rows
  have row2 := hc'.rows.overlay hj.rows
  have row3 := hd.rows.overlay hl.rows
  have row4 := hz.rows
  have ex1 : (↑(2:ℕ):ℝ)*(335/1000)+↑(329:ℕ)*(1/1000)=1-1/1000 := by norm_num
  have ex2 : (↑(3:ℕ):ℝ)*(320/1000)+↑(39:ℕ)*(1/1000)=1-1/1000 := by norm_num
  have ex3 : (↑(2:ℕ):ℝ)*(370/1000)+↑(259:ℕ)*(1/1000)=1-1/1000 := by norm_num
  have ex4 : (↑(999:ℕ):ℝ)*(1/1000)=1-1/1000 := by norm_num
  rw [ex1] at row1
  rw [ex2] at row2
  rw [ex3] at row3
  rw [ex4] at row4
  rw [show b+c+d+(i+(j+(l+z))) = (b+i)+(c+j)+(d+l)+z by abel]
  exact ((row1.join row2).join row3).join row4

theorem repeatable {A : Online} {p : ℝ} (hp : p < 249/1000)
    (act : Obeys A (Tie p)) : Repeatable A 15953 6962 := by
  intro t ht xs k g
  let m := t+↑(1998:ℕ)
  let u := m+↑(999:ℕ)
  let H := u+↑(3965:ℕ)
  have tm : t ≤ m := le_add_of_nonneg_right (by positivity)
  have mu : m ≤ u := le_add_of_nonneg_right (by positivity)
  have uh : u ≤ H := le_add_of_nonneg_right (by positivity)
  obtain ⟨ys,r,a,b,g1,e1,f1,ha,hb⟩ :=
    seeds act ht (mu.trans uh) mu g 1998 (show t+↑(1998:ℕ) ≤ m from le_rfl)
  have ha' : Uniform m H (1/1000) ((1998*667-999*89)+999*89) a := ha
  obtain ⟨zs,r',c,d,a',g2,e2,f2,hc,hd,ha2⟩ :=
    blocks hp act (ht.trans tm) uh g1 999 (show m+↑(999:ℕ) ≤ u from le_rfl) ha'
  have onl := g2.points act (ht.trans (tm.trans mu)) (e:=1/1000) (by norm_num) (by norm_num) 3965
  obtain ⟨o,ho,co,po⟩ :=
    split_points (e:=1/1000) zs 3965 (show u+↑(3965:ℕ) ≤ H from le_rfl)
  have close := (arrange mu ha2 hb hc hd).finish co po
  have merge : (zs : Bin) = (xs : Bin) + (r+r') + (b+c+d+a') := by
    apply add_right_cancel (b:=a)
    rw [e2,e1]; abel
  refine ⟨_,H,tm.trans (mu.trans uh),onl,_,?_,(f1.add f2).add close⟩
  rw [ho,merge]; abel

end Low

theorem many {A : Online} {c o : ℕ} (h : Repeatable A c o) (n : ℕ) :
    ∃ xs t, 0 ≤ t ∧ Ready A xs (n*c) t ∧ Full (n*o) (xs : Bin) := by
  induction n with
  | zero =>
    rw [zero_mul,zero_mul]
    exact ⟨[],0,le_rfl,Ready.nil ..,Full.nil⟩
  | succ n ih =>
    obtain ⟨xs,t,ht,g,f⟩ := ih
    obtain ⟨ys,u,hu,g',s,he,fs⟩ := h t ht xs _ g
    rw [Nat.succ_mul,Nat.succ_mul]
    exact ⟨ys,u,ht.trans hu,g',by rw [he]; exact f.add fs⟩

theorem beats {A : Online} {c o : ℕ} (h : Repeatable A c o) (hc : 16*o < 7*c)
    (ho : 1 ≤ o) (C : ℝ) (m : ℕ) :
    ∃ xs, Valid xs ∧ m ≤ opt xs ∧ 16/7*(opt xs:ℝ)+C < cost A xs := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (7*C) (m:ℝ))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  obtain ⟨xs,t,_,g,f⟩ := many h n
  have e := f.exact g.1
  refine ⟨xs,g.1,?_,?_⟩
  · rw [e]
    have small : m < n := by exact_mod_cast h2
    exact small.le.trans (Nat.le_mul_of_pos_right _ ho)
  have hd : 16*(o:ℝ)+1 ≤ 7*c := by exact_mod_cast (show 16*o+1 ≤ 7*c by omega)
  rw [cost,g.2.2.2,e]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n)]

theorem two_fail (p : ℝ) : ∃ A, Obeys A (Two p) ∧ Obeys A (Tie p) ∧
    ∀ C : ℝ, ∀ m : ℕ, ∃ xs, Valid xs ∧ m ≤ opt xs ∧
      (16:ℝ)/7*opt xs+C < cost A xs := by
  have act := obeys_make (possible p)
  refine ⟨_,two_of_tie act,act,?_⟩
  rcases lt_or_ge p (249/1000) with hp|hp
  · exact beats (Low.repeatable hp act) (by decide) (by decide)
  exact beats (High.repeatable hp act) (by decide) (by decide)

end OBP.EF.Binary
