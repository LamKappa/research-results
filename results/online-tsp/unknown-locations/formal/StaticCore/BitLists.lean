import StaticCore.BitFold
namespace OnlineRTSP.Bit
open Stack

variable {A B C I : Type} [Codec A] [Codec B] [Codec C]
variable {n : I → Nat} {s : I → Expr} {l v : I → List A}

theorem AtStep.prev_le (j : AtStep l) : width j.prev ≤ width (l j.i) := by
  have := width_append j.prev (j.a::j.rest)
  rw [j.eq]
  have := width_length (j.a::j.rest)
  omega

theorem AtStep.len_le (j : AtStep l) : j.prev.length ≤ width (l j.i) :=
  Nat.le_trans (Nat.le_of_succ_le (width_length _)) j.prev_le

omit [Codec A] in
theorem AtStep.prev_mem (j : AtStep l) {a} (h : a ∈ j.prev) : a ∈ l j.i := by
  rw [j.eq];exact List.mem_append_left _ h

omit [Codec A] in
theorem AtStep.mem (j : AtStep l) : j.a ∈ l j.i := by rw [j.eq];simp

omit [Codec A] [Codec B] in
theorem fold_cons (f : A → B) (t : List A) (u : List B) :
    t.foldl (fun v a => f a::v) u = (t.map f).reverse++u := by
  induction t generalizing u with
  | nil => rfl
  | cons a t ih => rw [List.foldl_cons,ih,List.map_cons,List.reverse_cons,List.append_assoc];rfl

theorem Ready.revAppend (data : Ready n s l) (tail : Ready n s v) :
    Ready n s (fun i => (l i).reverse++v i) := by
  let F := fun (_ : I) (u : List A) a => a::u
  have short : SmallSteps n l v F := by
    apply (((data.reindex AtStep.i).bound).plus (tail.reindex AtStep.i).bound).le
    intro j
    have m : j.acc v F = j.prev.reverse++v j.i := by
      simp [AtStep.acc,F]
    rw [m]
    have b := width_append j.prev.reverse (v j.i)
    rw [width_reverse] at b
    have := j.prev_le
    omega
  have r := data.foldWith tail short (fun a st _ => a.cons st)
  exact r.same (fun i => by simp [F])

theorem Ready.rev (data : Ready n s l) : Ready n s (fun i => (l i).reverse) :=
  (data.revAppend (data.nil _)).same (fun _ => List.append_nil _)

theorem Ready.append (data : Ready n s l) (tail : Ready n s v) :
    Ready n s (fun i => (l i)++v i) := (data.rev.revAppend tail).same (fun i => by simp)

structure Member (l : I → List A) where
  i : I
  a : A
  mem : a ∈ l i

theorem Ready.mapWith (data : Ready n s l) (f : I → A → B)
    (step : ∀ {z : Member l → Expr},
      Ready (fun j => n j.i) z (fun j => j.a) →
      Ready (fun j => n j.i) z (fun j => s j.i) →
      Ready (fun j => n j.i) z (fun j => f j.i j.a)) :
    Ready n s (fun i => (l i).map (f i)) := by
  have domain : Bounded (fun j : Member l => n j.i) (fun j => width (j.a,s j.i)) := by
    apply ((((data.reindex Member.i).bound).plus (data.input.reindex Member.i)).plus
      (Bounded.const _ 1)).le
    intro j;rw [width_pair];exact Nat.add_le_add (Nat.add_le_add (width_mem j.mem) (Nat.le_refl _)) (Nat.le_refl _)
  have t := Ready.id (a:=fun j : Member l => (j.a,s j.i)) domain
  have val := step t.fst t.snd
  obtain ⟨p,b⟩ := val.bound
  let F := fun (i : I) (u : List B) a => f i a::u
  let nil := fun _ : I => ([] : List B)
  have short : SmallSteps n l nil F := by
    obtain ⟨q,h⟩ := data.bound
    refine ⟨(p+1)*q+1,fun j => ?_⟩
    have m : j.acc nil F = (j.prev.map (f j.i)).reverse := by
      simp [AtStep.acc,nil,F]
    change width (j.acc nil F) ≤ (p.atN (n j.i)+1)*q.atN (n j.i)+1
    rw [m,width_reverse]
    have bd : ∀ y ∈ j.prev.map (f j.i), width y ≤ p.atN (n j.i) := by
      intro y hy
      obtain ⟨a,e,rfl⟩ := List.mem_map.mp hy
      exact b ⟨_,a,j.prev_mem e⟩
    apply Nat.le_trans (width_list bd)
    rw [List.length_map]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_trans j.len_le (h j.i))) (Nat.le_refl _)
  have res : Ready n s (fun i => (l i).foldl (F i) []) := by
    apply data.foldWith (data.nil _) short
    intro z a st hi
    let c : AtStep l → Member l := fun j => ⟨j.i,j.a,j.mem⟩
    exact ((val.reindex c).after (a.pair hi)).cons st
  exact res.rev.same (fun i => by simp only [F,fold_cons,List.append_nil,List.reverse_reverse])

theorem Ready.mapList {f : A → B} (h : Ready n s l) (g : PolyTime f) :
    Ready n s (fun i => (l i).map f) := h.mapWith (fun _ => f) (fun v _ => v.map g)

omit [Codec A] in
theorem Ready.inMap {y : I → B} {z : Member l → Expr} (h : Ready n s y)
    (v : Ready (fun j => n j.i) z (fun j => s j.i)) :
    Ready (fun j => n j.i) z (fun j => y j.i) := (h.reindex Member.i).after v
end OnlineRTSP.Bit
