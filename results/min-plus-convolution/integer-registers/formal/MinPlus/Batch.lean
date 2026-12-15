import MinPlus.Records
import IntegerPrice

namespace MinPlus
open RealT4 RealT4.AP
noncomputable section

abbrev Table (α : Type) := Array α
def rd {α} [Inhabited α] (v : Table α) (o : ℕ) := v[o]?.getD default
def build {α} (n : ℕ) (fn : ℕ → α) : Table α := ((List.range n).map fn).toArray
theorem get_build {α} [Inhabited α] {o n : ℕ} (ho : o < n) (fn : ℕ → α) :
    rd (build n fn) o = fn o := by
  simp [rd,build,List.getElem?_map,List.getElem?_range ho]

structure Run (α : Type) where
  val : α
  cost : ℕ

namespace Frame
variable (f : Frame)
def n := f.N*f.b
def per := 10000 * (wordBits f.u)^2
def scan := f.n * f.per
def budget := 10^11 * f.n * slack (4*f.n)^5 * (f.u+1)^4 + 8*f.scan

abbrev Choices := Table (ℕ × ℕ)
abbrev Anchors := Table ℕ
def requests (P : Anchors) (Z : Choices) (C : Anchors) :=
  (List.range f.n).map fun o =>
    f.query (o/f.b) (o%f.b) (rd P o) (rd Z o).1 (rd Z o).2 (rd C o)

def batch (s h : ℕ) (P : Anchors) (Z : Choices) (C : Anchors) : Run (Table ℤ) :=
  let X := f.lefts s h
  let Y := f.rights s
  let Q := f.requests P Z C
  let out := IntegerAP.run f.u X Y Q
  ⟨out.data.toArray, out.cost*(wordBits f.u)^2 +
    (X.length+Y.length+Q.length+f.n)*f.per⟩

def Safe (P : Anchors) (Z : Choices) (C : Anchors) :=
  ∀ o, o < f.n → rd P o < f.b ∧ (rd Z o).1 < 2 ∧ (rd Z o).2 < 2 ∧ rd C o < f.R

theorem idx {o : ℕ} (ho : o < f.n) : o/f.b < f.N ∧ o%f.b < f.b :=
  ⟨(Nat.div_lt_iff_lt_mul f.bp).mpr ho,Nat.mod_lt _ f.bp⟩

theorem pack_bound {x y : ℕ} (hx : x < f.R) (hy : y < f.R) :
    x*f.R+y ≤ lim f.u := by
  rw [← f.big]
  have h := Nat.mul_le_mul_right f.R hx
  rw [Nat.succ_mul] at h
  exact (show x*f.R+y ≤ f.R^2 by rw [pow_two]; omega).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

variable {f} (hf : f.Good)
include hf
theorem span : 4*f.n ≤ lim f.u := by
  have hr := roomR hf
  have hb := f.bn
  rw [n,← Nat.mul_assoc,← f.big]
  exact (Nat.mul_le_mul hr.le (show f.b ≤ f.R by omega)).trans
    (by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide))

theorem single {x : ℕ} (h : x < f.R) : x ≤ lim f.u := by
  have := roomR hf
  rw [← f.big]
  exact h.le.trans (by simpa using Nat.pow_le_pow_right (show 0 < f.R by omega) (show 1 ≤ 3 by decide))

theorem legal {P : Anchors} {Z : Choices} {C : Anchors} (safe : f.Safe P Z C) (s h : ℕ) :
    RawOK f.u 1 (f.lefts s h) (f.rights s) (f.requests P Z C) := by
  have hr := roomR hf
  have hn := span hf
  have hb := f.bn
  have hl := lim_pos f.u
  refine ⟨by decide, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [lefts,grid_len]; unfold n at hn; omega
  · simp only [rights,grid_len]; unfold n at hn; nlinarith only [hn]
  · simp only [requests,List.length_map,List.length_range]; omega
  · intro z hz
    obtain ⟨l,hl',i,hi,rfl⟩ := grid_mem hz
    have hd := dig_lt s (f.U (l/f.b) i)
    have he := (Nat.div_le_self _ (2^s)).trans_lt (hf.xl (f.a (l/f.b) i))
    simp only [L]
    refine ⟨f.pack_bound (by omega) ((Nat.div_le_self i _).trans_lt (by omega)),
      f.pack_bound (by omega) (delta he _),by decide,hl⟩
  · intro z hz
    obtain ⟨q,hq,r,hr',rfl⟩ := grid_mem hz
    have hd := dig_lt s (f.Y (q+f.b-r))
    have he := (Nat.div_le_self _ (2^s)).trans_lt (hf.yl q)
    simp only [D]
    exact ⟨f.pack_bound (by omega) (delta he _),single hf (by omega),hl⟩
  · intro z hz
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hz
    have hi := List.mem_range.mp ho
    obtain ⟨hk,hg⟩ := f.idx hi
    obtain ⟨hp,hx,hy,hc⟩ := safe o hi
    have ha := f.al hg hp
    have hj := f.jl hk (o%f.b) (rd P o)
    simp only [query]
    exact ⟨f.pack_bound (by omega) hc,single hf (by omega)⟩

variable {P : Anchors} {Z : Choices} {C : Anchors} {o : ℕ}
theorem cost_batch (safe : f.Safe P Z C) (s h : ℕ) :
    (f.batch s h P Z C).cost ≤ f.budget := by
  have hx : (f.lefts s h).length = f.n := by simp [lefts,n]
  have hy : (f.rights s).length = 4*f.n := by simp [rights,n]; ring
  have hq : (f.requests P Z C).length = f.n := by simp [requests]
  have hn : 1 ≤ f.n := Nat.mul_pos f.np f.bp
  have ht := IntegerAP.priced (legal hf safe s h) hn hx.le hy.le (by omega)
  refine Nat.add_le_add ht ?_
  rw [hx,hy,hq,scan,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem read_batch (safe : f.Safe P Z C) (s h : ℕ) (ho : o < f.n) :
    rd (f.batch s h P Z C).val o =
      rawAnswer (f.lefts s h) (f.rights s)
        (f.query (o/f.b) (o%f.b) (rd P o) (rd Z o).1 (rd Z o).2 (rd C o)) 0 := by
  change rd (IntegerAP.solve _ _ _ _).toArray o = _
  rw [IntegerAP.solve_eq (legal hf safe s h)]
  unfold requests
  rw [List.map_map]
  exact get_build ho _

theorem read_digit (safe : f.Safe P Z C) (t h : ℕ) (ho : o < f.n) :
    rd (f.batch (t+1) h P Z C).val o =
      Diag.count (f.U (o%f.b)) (f.V (o/f.b) (o%f.b)) f.b t
         (rd P o) (rd Z o).1 (rd Z o).2 h (rd C o) := by
  obtain ⟨hp,hx,hy,hc⟩ := safe o ho
  obtain ⟨hk,hg⟩ := f.idx ho
  rw [read_batch hf safe _ _ ho,raw hf hk hg hp hx hy hc]
  simp [dig,Diag.count,total]

def zeroes (f : Frame) : Anchors := build f.n (fun _ => 0)
def fill (f : Frame) (x y : ℕ) : Choices := build f.n (fun _ => (x,y))
def optimal (f : Frame) (s : ℕ) (P : Anchors) :=
  ∀ o, o < f.n → Diag.Best (f.U (o%f.b)) (f.V (o/f.b) (o%f.b)) f.b s (rd P o)
theorem allsafe {s x y : ℕ} (hP : f.optimal s P) (hx : x < 2) (hy : y < 2) :
    f.Safe P (f.fill x y) f.zeroes := by
  intro o ho
  rw [fill,zeroes,get_build ho,get_build ho]
  have := roomR hf
  exact ⟨(hP o ho).1,hx,hy,by omega⟩

theorem final_read (hP : f.optimal 0 P) (ho : o < f.n) :
    rd (f.batch 0 f.d P (f.fill 0 0) f.zeroes).val o =
      Diag.recount (f.U (o%f.b)) (f.V (o/f.b) (o%f.b)) f.b (rd P o) := by
  have hs := allsafe hf hP (by decide : 0 < 2) (by decide : 0 < 2)
  obtain ⟨hk,hg⟩ := f.idx ho
  rw [read_batch hf hs _ _ ho,fill,zeroes,get_build ho,get_build ho,
      raw hf hk hg (hP o ho).1 (by decide) (by decide) (by have := roomR hf; omega)]
  apply total_congr
  intro i hi
  simp [dig,Nat.div_eq_of_lt (show i < 2^f.d from List.mem_range.mp hi)]
end Frame
end
end MinPlus
