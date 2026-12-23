import Observed
namespace UnknownLocations.Reverse
open Lift Observed

def scale (A : List Job) := walk depot (fallback A)/2
def twig (A : List Job) (k : Nat) := scale A / (2*(k:Rat)*A.length)

def testLog (k : Nat) (Z : List Job → Log) (A : List Job) : Trial → List Mark
  | none => markOrder (labels A k) (Z (first A k (twig A k))).order
  | some (a,q) => keepOld (both A k q)
      (Z (second A k q (twig A k) (a*scale A))).order

def reduced (k : Nat) (Z : List Job → Log) (A : List Job) :=
  extract A k (testLog k Z A)

variable {A B : List Job} {δ β η H : Rat} {Z : List Job → Log} {k q : Nat}

theorem scale_bounds (m : Calendar A) (sep : Separated A)
    (opt : B.Perm A) (price : walk depot B = H)
    (minimum : ∀ l, l.Perm A → H ≤ walk depot l) :
    0 ≤ scale A ∧ scale A ≤ H ∧ H ≤ 2*scale A ∧ (A ≠ [] → 0 < scale A) := by
  have ⟨p,e⟩ := onPath m (fun _ h => h) m.rows.ids.2 opt
  have a := minimum _ p
  have b := walk_nn m (List.mem_cons_self ..) p.subset
  have c : tailCost B ≤ walk depot B := by
    cases B with
    | nil => simp [tailCost,walk,dist]
    | cons x l =>
      have h := m.valid depot (.head _) x (.tail _ (opt.subset (.head _)))
      rw [tailCost,walk]; grind
  unfold scale
  refine ⟨by grind,by grind,by grind,?_⟩
  intro ne
  have ph : 0 < H := by
    cases B with
    | nil => exact False.elim (ne opt.symm.eq_nil)
    | cons x l =>
      have mem := opt.subset (List.mem_cons_self ..)
      have nn := m.valid depot (.head _) x (.tail _ mem)
      have nz := (List.pairwise_cons.mp sep).1 x mem
      have wt := walk_nn m (List.mem_cons.mpr (.inr mem)) (List.cons_subset.mp opt.subset).2
      rw [walk] at price;grind
  grind

theorem twig_bounds (m : Calendar A) (sep : Separated A) (hk : 0 < k)
    (opt : B.Perm A) (price : walk depot B=H)
    (minimum : ∀ l, l.Perm A → H ≤ walk depot l) (ne : A ≠ []) :
    0 < twig A k ∧ 2*twig A k ≤ H ∧ k*(B.length:Rat)*(2*twig A k) ≤ H := by
  obtain ⟨_,up,_,pos⟩ := scale_bounds m sep opt price minimum
  have kn := Rat.natCast_le_natCast.mpr (show 1 ≤ k by omega)
  have an := Rat.natCast_le_natCast.mpr (show 1 ≤ A.length from List.length_pos_iff.mpr ne)
  have big : (1:Rat) ≤ k*(A.length:Rat) := by
    have := Rat.mul_le_mul_of_nonneg_right kn (show 0 ≤ (A.length:Rat) from Rat.natCast_nonneg)
    grind
  have den : 0 < 2*(k:Rat)*A.length := by grind
  have d : 0 < twig A k := by
    rw [twig,Rat.div_def]; exact Rat.mul_pos (pos ne) (Rat.inv_pos.mpr den)
  have exactCost : twig A k * (2*(k:Rat)*A.length) = scale A :=
    Rat.div_mul_cancel (by grind)
  have low := Rat.mul_le_mul_of_nonneg_right big (show 0 ≤ twig A k by grind)
  rw [opt.length_eq]
  exact ⟨d,by grind,by grind⟩

theorem nonempty (ne : A ≠ []) (hk : 0 < k) : first A k δ ≠ [] := by
  intro e
  have h := List.flatMap_eq_nil_iff.mp (List.map_eq_nil_iff.mp e) 0 (List.mem_range.mpr hk)
  exact ne (List.map_eq_nil_iff.mp h)

theorem allOld (m : Calendar A) (Zok : Necessary Z β) (p : 0 ≤ scale A) (d : 0 ≤ twig A k) :
    AllOld A k (testLog k Z A) := by
  intro z _
  cases z with
  | none =>
    have h := (Zok.feasible _ (valid_old (k:=k) m d)).1
    exact (restored m d (old_ok m k) (fun _ v => (tag v).1) h).1
  | some pair =>
    rcases pair with ⟨a,q⟩
    have h := (Zok.feasible _ (valid_both (k:=k) (q:=q) m d
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=a)) p))).1
    exact filter_old (restored m d (marks_ok m k q) (fun _ v => members v) h).1

theorem pay_old (m : Calendar A) (Zok : Necessary Z β) (hb : 1 ≤ β)
    (ne : A ≠ []) (hk : 0 < k) (p : B.Perm A) (price : walk depot B = H)
    (hd : 0 ≤ twig A k) (hδ : 2*twig A k ≤ H) :
    (Z (first A k (twig A k))).first + travel (twig A k) root (testLog k Z A none)
      ≤ β*((k:Rat)*H)+H := by
  let input := first A k (twig A k)
  have v : Calendar input := valid_old m hd
  have h := Zok.feasible input v
  have sub : ∀ y ∈ labels A k, y.site ∈ A := fun _ e => (tag e).1
  have t := h.pay (H:=H) (by grind) (radii m p price hd hδ sub) (nonempty ne hk)
  rw [testLog,(restored m hd (old_ok m k) sub h.1).2]
  have b := Zok.bound input v ⟨0,0,fun j hj => .inl (oldtime m j hj)⟩
  have u := Rat.mul_le_mul_of_nonneg_left (old_compare (k:=k) m p price hd)
    (show 0 ≤ β by grind)
  unfold input at *
  grind

theorem pay_new (m : Calendar A) (sep : Separated A) (Zok : Necessary Z β)
    (hb : 1 ≤ β) (ne : A ≠ []) (hk : 0 < k) (p : B.Perm A) (price : walk depot B = H)
    (hd : 0 ≤ twig A k) (hδ : 2*twig A k ≤ H) (bd : k*(B.length:Rat)*(2*twig A k) ≤ H)
    (a q : Nat) (trial : some (a,q) ∈ tests k)
    (after : (Z (first A k (twig A k))).first < a*scale A) (lim : a*scale A ≤ q*H) :
    ∃ R : List Mark, R.Perm (more A k q) ∧
      (Z (first A k (twig A k))).first + travel (twig A k) root (testLog k Z A (some (a,q)) ++ R)
      ≤ β*((k:Rat)*H+H)+H := by
  let d := twig A k
  let t := a*scale A
  let old := first A k d
  let added := news A k q d t
  have oldValid : Calendar old := valid_old m hd
  have o := Zok.feasible _ oldValid
  have oldNonempty : old ≠ [] := nonempty ne hk
  have seen : Seen (Z old) t := ⟨fun e => oldNonempty (o.1.symm.trans (by rw [e])).eq_nil,after⟩
  have ht : 0 < t := by have aa : 0 ≤ (Z old).first := o.2.1;have bb := seen.2;grind
  have valid : Calendar (old++added) := by rw [←unchanged]; exact valid_both m hd (Rat.le_of_lt ht)
  have late : ∀ j ∈ added, j.time=t := newtime m
  have same := Zok.first_same old added t valid (fun j hj => by rw [late _ hj];exact Rat.le_refl) seen
  have h := Zok.feasible _ valid
  have nc : old++added ≠ [] := by simp [oldNonempty]
  have obs : Seen (Z (old++added)) t := ⟨fun e => nc (h.1.symm.trans (by rw [e])).eq_nil,by rw [same];exact after⟩
  have pr := Zok.priority old added t valid (oldtime m) ht (away m sep hd) late obs
  have two : Two (old++added) := by
    refine ⟨0,t,?_⟩
    intro j hj
    rcases List.mem_append.mp hj with e|e
    · exact .inl (oldtime m j e)
    · exact .inr (late j e)
  have b := Zok.bound _ valid two
  have eq : old++added = second A k q d t := unchanged.symm
  rw [eq] at pr h nc b same
  obtain ⟨R,rp,join⟩ := both_order m pr
  refine ⟨R,rp,?_⟩
  have sub : ∀ y ∈ both A k q, y.site ∈ A := fun _ h => members h
  have pay := h.pay (H:=H) (by grind) (radii m p price hd hδ sub) nc
  have travelEq := (restored m hd (marks_ok m k q) sub h.1).2
  rw [join] at travelEq
  have qk : q ≤ k := by
    rcases List.mem_cons.mp trial with no|yes
    · contradiction
    obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp yes
    obtain ⟨j,hj,hj'⟩ := List.mem_map.mp mem
    have u := List.mem_range.mp hj
    simp only [Option.some.injEq,Prod.mk.injEq] at hj'; omega
  have c := Rat.mul_le_mul_of_nonneg_left (new_compare m p price hd (Rat.le_of_lt ht) lim qk bd)
    (show 0 ≤ β by grind)
  change (Z old).first + travel d root (keepOld (both A k q) (Z (second A k q d t)).order ++ R) ≤ _
  rw [travelEq,←same]
  exact Rat.le_trans pay (by have := Rat.le_trans b c; grind)

theorem reduction (m : Calendar A) (sep : Separated A) (Zok : Necessary Z β) (hb : 1 ≤ β)
    (hk : 0 < k) (slack : β+4 ≤ (k:Rat)*η) :
    (reduced k Z A).Perm A ∧ ∀ l : List Job, l.Perm A →
      walk depot (reduced k Z A) ≤ (β-1+η)*walk depot l := by
  obtain ⟨⟨B,p,price⟩,minimum⟩ := Paper.H_ok A
  obtain ⟨nn,lo,hi,_⟩ := scale_bounds m sep p price minimum
  by_cases ne : A = []
  · have hd : 0 ≤ twig A k := by simp [twig,ne,Rat.div_def]
    have per := extract_perm (allOld m Zok nn hd)
    have e := per.trans (show A.Perm [] by rw [ne])
    exact ⟨per,fun l lperm => by rw [reduced,e.eq_nil,(lperm.trans (by rw [ne])).eq_nil];simp [walk,dist]⟩
  obtain ⟨d,hδ,bd⟩ := twig_bounds m sep hk p price minimum ne
  have hd := Rat.le_of_lt d
  have base := (Zok.feasible _ (valid_old (k:=k) m hd)).2.1
  have ans := table_result m p price minimum lo hi base hd hk hb slack
    (allOld m Zok nn hd) (pay_old m Zok hb ne hk p price hd hδ)
    (pay_new m sep Zok hb ne hk p price hd hδ bd)
  have ep : 0 ≤ η := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr hk);grind
  exact ⟨ans.1,fun l h => Rat.le_trans ans.2
    (Rat.mul_le_mul_of_nonneg_left (minimum l h) (by grind))⟩
end UnknownLocations.Reverse
