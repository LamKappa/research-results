import Candidate.Dispatch.Model
import OBP.Basic

/-! The offline benchmark uses one dated, nonempty slot per paid bin.
Undo one occurrence at a time, leaving the dispatch date of its slot
fixed, to recover an immediate assignment in the given arrival order. -/
namespace OBP.Dispatch
open Multiset

@[simp] theorem cargo_nil : cargo [] = 0 := rfl
@[simp] theorem cargo_cons (b : Trip) (s : Schedule) :
    cargo (b::s) = b.goods + cargo s := by simp [cargo,loads]
@[simp] theorem cargo_append (s t : Schedule) :
    cargo (s++t) = cargo s + cargo t := by simp [cargo,loads]

theorem cargo_mem {x : Item} {s : Schedule} : x ∈ cargo s ↔ ∃ b ∈ s, x ∈ b.goods := by
  induction s with
  | nil => simp
  | cons b s ih => simp [ih]

theorem cargo_zero {s : Schedule} : cargo s = 0 ↔ ∀ b ∈ s, b.goods = 0 := by
  constructor
  · intro h b hb
    by_contra hn
    obtain ⟨x,hx⟩ := exists_mem_of_ne_zero hn
    have he := cargo_mem.mpr ⟨b,hb,hx⟩
    simp [h] at he
  · induction s with
    | nil => simp
    | cons a l ih =>
      intro h
      obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
      simp [ha,ih hl]

theorem Loaded.sound {xs : List Item} {s : Schedule} (h : Loaded xs s) :
    cargo s = (xs : Bin) ∧ ∀ b ∈ s, Safe b := by
  induction h with
  | empty s h =>
    refine ⟨cargo_zero.mpr h,fun b hb => ?_⟩
    simp [Safe,h b hb]
  | @put xs p q b t x prev room ha hd ih =>
    obtain ⟨eq,safe⟩ := ih
    simp only [List.forall_mem_append,List.forall_mem_cons] at safe ⊢
    refine ⟨?_,safe.1,?_,safe.2.2⟩
    · simp only [cargo_append,cargo_cons] at eq ⊢
      change _ + ((x ::ₘ b) + _) = x ::ₘ (xs : Bin)
      rw [cons_add,add_cons,eq]
    · change vol (x ::ₘ b) ≤ 1 ∧ ∀ y ∈ x ::ₘ b, y.a ≤ t ∧ t ≤ y.d
      rw [vol_cons,add_comm]
      exact ⟨room,forall_mem_cons.mpr ⟨⟨ha,hd⟩,safe.2.1.2⟩⟩

theorem assign {xs : List Item} {s : Schedule} (hv : Valid xs)
    (eq : cargo s = (xs : Bin)) (safe : ∀ b ∈ s, Safe b) : Loaded xs s := by
  induction xs generalizing s with
  | nil => exact .empty s (cargo_zero.mp eq)
  | cons x xs ih =>
    obtain ⟨⟨u,t⟩,hu,hx⟩ := cargo_mem.mp (show x ∈ cargo s by rw [eq]; simp)
    obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hu
    change x ∈ u at hx
    obtain ⟨b,rfl⟩ := exists_cons_of_mem hx
    simp only [List.forall_mem_append,List.forall_mem_cons] at safe
    have hb : vol (x ::ₘ b) ≤ 1 ∧ ∀ y ∈ x ::ₘ b, y.a ≤ t ∧ t ≤ y.d := safe.2.1
    rw [vol_cons,forall_mem_cons] at hb
    refine .put (ih hv.1 ?_ ?_) (by rw [add_comm]; exact hb.1) hb.2.1.1 hb.2.1.2
    · simp only [cargo_append,cargo_cons] at eq ⊢
      change _ + ((x ::ₘ b) + _) = x ::ₘ (xs : Bin) at eq
      rw [cons_add,add_cons] at eq
      exact (cons_inj_right _).mp eq
    · simp only [List.forall_mem_append,List.forall_mem_cons]
      exact ⟨safe.1,⟨by change vol b ≤ 1; linarith [hb.1,hv.2.2.2.1],hb.2.2⟩,safe.2.2⟩

theorem Complete.loaded {xs s} (h : Complete xs s) (hv : Valid xs) : Loaded xs s :=
  assign hv h.1 (fun b hb => (h.2 b hb).2)

theorem schedule_pack (s : Schedule) (h : ∀ b ∈ s, Safe b) :
    Pack s.length (cargo s) := by
  induction s with
  | nil => exact .nil
  | cons b l ih =>
    obtain ⟨hb,hl⟩ := List.forall_mem_cons.mp h
    rw [cargo_cons,List.length_cons]
    exact .add ⟨hb.1,b.time,hb.2⟩ (ih hl)

theorem Achievable.pack {xs n} (h : Achievable xs n) : Pack n (xs : Bin) := by
  obtain ⟨s,rfl,h,_⟩ := h
  rw [← h.sound.1]
  exact schedule_pack s h.sound.2

/-- The old offline partition permits empty padding. Drop that padding
rather than assuming the number of rows in a certificate is minimal. -/
theorem timetable {n : ℕ} {b : Bin} (h : Pack n b) :
    ∃ s : Schedule, s.length ≤ n ∧ cargo s = b ∧ ∀ z ∈ s, z.goods ≠ 0 ∧ Safe z := by
  induction h with
  | nil => exact ⟨[],by simp⟩
  | @add n b c hc _ ih =>
    obtain ⟨s,hs,eq,good⟩ := ih
    by_cases he : c = 0
    · rw [he,zero_add]; exact ⟨s,hs.trans n.le_succ,eq,good⟩
    obtain ⟨hv,t,ht⟩ := hc
    refine ⟨⟨c,t⟩ :: s,by simpa using Nat.succ_le_succ hs,?_,?_⟩
    · rw [cargo_cons,eq]
    · exact List.forall_mem_cons.mpr ⟨⟨he,hv,ht⟩,good⟩

theorem least_schedule {xs} (hv : Valid xs) :
    Achievable xs (opt xs) ∧ ∀ n, Achievable xs n → opt xs ≤ n := by
  have least : ∀ n, Achievable xs n → opt xs ≤ n := fun _ h => opt_le h.pack
  obtain ⟨s,le,eq,good⟩ := timetable (opt_pack hv)
  have hs : Achievable xs s.length :=
    ⟨s,rfl,Complete.loaded ⟨eq,good⟩ hv,fun z hz => (good z hz).1⟩
  exact ⟨le_antisymm le (least _ hs) ▸ hs,least⟩

theorem optimum_eq {xs} (hv : Valid xs) : optimum xs = opt xs := by
  classical
  have h : ∃ n, Achievable xs n := ⟨_,(least_schedule hv).1⟩
  rw [optimum,dite_eq_left h]
  exact le_antisymm (Nat.find_min' h (least_schedule hv).1)
    ((least_schedule hv).2 _ (Nat.find_spec h))

theorem optimum_spec {xs} (hv : Valid xs) :
    Achievable xs (optimum xs) ∧ ∀ n, Achievable xs n → optimum xs ≤ n := by
  rw [optimum_eq hv]
  exact least_schedule hv

theorem volume_le {xs} (hv : Valid xs) : vol (xs : Bin) ≤ (optimum xs : ℝ) :=
  (optimum_spec hv).1.pack.volume

end OBP.Dispatch
