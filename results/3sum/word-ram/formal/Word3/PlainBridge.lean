import Word3.MainScreen

/-! Align the ranker's row stride and the column reader before specializing
the symbolic grid and the carry length to an input. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable (T : Routes.Kit κ p m k) (u : Instance) (v n b a w ell size : ℕ)
    {d : ℕ} (q : Pattern d)

def plain (p m k : ℕ) (u : Instance) (v n b a w ell size : ℕ) {d : ℕ} (q : Pattern d) :
    Job p rankOrder :=
  ⟨u,n,a,w,b,d,q,highRows p m (k*v),lowRows p m (k*v),tailRows p m (k*v),ell,size,k*v⟩

def choice : (plain p m k u v n b a w ell size q).Final := by
  simp only [Job.Final,Job.dim,plain]
  exact Last.plan T u v b (n^a) q

theorem plain_corrected (site : ℕ) (s : Store) (t : Columns.Job (d+1))
    (given : (plain p m k u v n b a w ell size q).returnedFixed
      (choice T u v n b a w ell size q) site
      (Last.fA T u v b (n^a) q t) (Last.fB T u v b (n^a) q t) s) :
    Columns.Corrected u (Columns.primary u.C) (Columns.columnFor T u v b (n^a) q) t site s := by
  simp only [Job.returnedFixed,choice,Job.D,plain,id_eq] at given
  exact Last.corrected T u v b (n^a) q (Columns.primary_ok u) t site s given

end Word3.Main
