import RP.SF167.TimeAnchors
namespace Tempo
open QCode R67 R67.Parcel R67.Parcel.Dispatch Finset

variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word} {l : ∀ i,List (A i)} {r : ∀ i,List (B i)}

theorem Ready.pairList (hl : Ready m x l) (hr : Ready m x r) :
    Ready m x (fun i => l i ×ˢ r i) :=
  hl.concatMap (fun i a => (r i).map (fun b => (a,b))) fun u _ ha _ =>
    (hr.via u).map _ fun v _ hb _ => (ha.via v).zip hb

def addCut {α : Type} (a : α) (l : List (Cut α)) : List (Cut α) :=
  ([],a,l.map (fun c => c.2.1))::l.map (fun c => (a::c.1,c.2))

theorem cut_middle {α : Type} (l : List α) : (breaks l).map (fun c => c.2.1)=l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [breaks,List.map_cons,List.map_map]
    exact congrArg (j::·) ih

theorem cut_fold {α : Type} (l : List α) : l.foldr addCut []=breaks l := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons,ih,addCut,cut_middle,breaks]

theorem Ready.breaks (hl : Ready m x l) :
    Ready m x (fun i => Dispatch.breaks (l i)) := by
  have h := Capped.tape hl
  have v := h.list hl.lengthBound
  have z := (v.pair (h.pair v)).list hl.lengthBound
  have hk := z.tame (v:=fun _ => []) (l:=l) (f:=fun _ => addCut)
    (by
      intro i t he
      rw [cut_fold]
      refine ⟨(size_breaks _).le.trans he.length_le,?_⟩
      rintro ⟨a,b,c⟩ hb
      have he' := from_break.mp hb
      have ht := he.length_le
      rw [he',List.length_append,List.length_cons] at ht
      dsimp only
      rw [he'] at he
      exact ⟨⟨by omega,fun _ u => he.subset (List.mem_append.mpr (.inl u))⟩,
        he.subset (List.mem_append.mpr (.inr List.mem_cons_self)),
        by omega,fun _ u => he.subset (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ u)))⟩)
  refine (hl.induct (Ready.nil ..) hk ?_).change fun _ => cut_fold ..
  intro J j y u a t ha ht _
  exact ((Ready.nil ..).zip (ha.zip (ht.map _ fun _ _ hc _ => hc.proj2.proj1))).cons
    (ht.map _ fun v _ hc _ => ((ha.via v).cons hc.proj1).zip hc.proj2)

theorem key_union {T G V : Type} [DecidableEq T] [DecidableEq G] (d : Device V T G) (l : List G) :
    tags d l=l.toFinset.biUnion (fun i => (d.info i).keys) := by
  induction l with
  | nil => simp [tags,allKeys]
  | cons a l ih =>
    rw [tags,List.map_cons,allKeys,← tags,ih,List.toFinset_cons,Finset.biUnion_insert]

theorem Circuit.tags {V T : I → Type} [∀ i,QCode (V i)] [∀ i,QCode (T i)]
    [∀ i,DecidableEq (T i)] [∀ i,DecidableEq (A i)] {d : ∀ i,Device (V i) (T i) (A i)}
    (hd : Circuit m x d) (hl : Ready m x l) :
    Ready m x (fun i => Dispatch.tags (d i) (l i)) :=
  (hl.toSet.biUnion _ (fun r _ ha _ => hd.keys r _ ha)).change fun _ => (key_union ..).symm

end Tempo
