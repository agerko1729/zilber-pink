import ZilberPink.EllipticPeriods.Multiplicity
import ZilberPink.SchneiderArithmetic

/-!
# Integral jets of an exponential and a Weierstrass function

After scaling, the vector field in the elliptic coordinates is
the same as for a product of two elliptic curves. The other
component of the vector field is Euler's derivative. Grid width
and all coefficient costs are the same as in the elliptic case.
-/

namespace ZilberPink.Schneider.ExpPeriod

open RatioLog
noncomputable section

variable {K E : Type} [Field K] [Field E]

def flow (a h d b z x y : K) : ℕ → ℕ → ℕ → ℕ → K
  | 0,i,j,k => z^i*(x^j*y^k)
  | r+1,i,j,k =>
    let t := flow a h d b z x y r
    a*d*i*t i j k + increment a h b j k (t i (j-1) (k+1)) (t i (j+2) (k-1)) (t i j (k-1))

theorem map_flow (σ : K →+* E) (a h d b z x y : K) (r i j k : ℕ) :
    σ (flow a h d b z x y r i j k) = flow (σ a) (σ h) (σ d) (σ b) (σ z) (σ x) (σ y) r i j k := by
  induction r generalizing i j k with
  | zero => simp only [flow,map_mul,map_pow]
  | succ r ih => simp only [flow,increment,map_add,map_mul,map_natCast,map_ofNat,ih]

variable {m L N : ℕ} {a h d b z x y v : K}

private theorem increment_bound (ha : Sized a m) (hh : Sized h m) (hd : Sized d m)
    {i j p : ℕ} (hi : i ≤ 2^m) (hj : j ≤ 2^m) (h₆ : 6 ≤ 2^m)
    (hx : Sized x p) (hy : Sized y p) (hv : Sized v p) :
    Sized (increment a h d i j x y v) (p+3*m+2) := by
  have hs := (((Sized.nat hi).mul ha).mul hx).mono (show m+m+p ≤ m+(m+p+1) by omega)
  have ht : Sized (6:K) m := by simpa using (Sized.nat (K:=K) h₆)
  have hu := (Sized.nat hj).mul ((ht.mul hy).add (hh.mul hv))
  exact (hd.mul (hs.add hu)).mono (by omega)

theorem flow_bound (ha : Sized a m) (hh : Sized h m) (hd : Sized d m) (hb : Sized b m)
    (hz : Sized z m) (hx : Sized x m) (hy : Sized y m) (hN : N+6 ≤ 2^m)
    {r i j k : ℕ} (hn : i+j+k+2*r ≤ N) :
    Sized (flow a h d b z x y r i j k) (m*N+(3*m+3)*r) := by
  induction r generalizing i j k with
  | zero =>
    refine ((hz.pow i).mul ((hx.pow j).mul (hy.pow k))).mono ?_
    simpa only [mul_zero,add_zero,mul_add,add_assoc] using Nat.mul_le_mul_left m hn
  | succ r ih =>
    have hp := (((ha.mul hd).mul (Sized.nat (K:=K) (by omega : i ≤ 2^m))).mul
      (ih (i:=i) (j:=j) (k:=k) (by omega))).mono
      (show m+m+m+(m*N+(3*m+3)*r) ≤ (m*N+(3*m+3)*r)+3*m+2 by omega)
    have hq := increment_bound ha hh hb (i:=j) (j:=k) (by omega) (by omega) (by omega)
      (ih (i:=i) (j:=j-1) (k:=k+1) (by omega))
      (ih (i:=i) (j:=j+2) (k:=k-1) (by omega))
      (ih (i:=i) (j:=j) (k:=k-1) (by omega))
    exact (hp.add hq).mono (by rw [mul_add]; omega)

def datum (a h d b z x y : K) (r : ℕ) (i : Grid L) :=
  a^(2*L-(i.1.val+i.2.val))*flow a h d b z x y r i.1.val i.2.val 0

def row (a h d b z x y : K) (c : Grid L → ℤ) (r : ℕ) :=
  ∑ i, (c i:K) * datum a h d b z x y r i

theorem map_row (σ : K →+* E) (a h d b z x y : K) (c : Grid L → ℤ) (r : ℕ) :
    σ (row a h d b z x y c r) = row (σ a) (σ h) (σ d) (σ b) (σ z) (σ x) (σ y) c r := by
  simp only [row,datum,map_sum,map_intCast,map_mul,map_pow,map_flow]

variable (F : Seed K m)

def test (c : Grid L → ℤ) (r : ℕ) : K := row (F.a:K) F.h F.d F.b (F.a:K) F.x F.y c r

theorem datum_bound (hN : 2*L+2*N+6 ≤ 2^m) {r : ℕ} (hr : r ≤ N) (i : Grid L) :
    Sized (datum (F.a:K) F.h F.d F.b (F.a:K) F.x F.y r i) (expense m L N) := by
  have ha := Sized.nat (K:=K) F.a_le
  have hu := flow_bound ha F.hh (Sized.nat F.d_le) F.hb ha F.hx F.hy hN
    (r:=r) (i:=i.1.val) (j:=i.2.val) (k:=0) (by have := i.1.isLt; have := i.2.isLt; omega)
  have he := (ha.pow (2*L-(i.1.val+i.2.val))).mul hu
  refine he.mono (le_trans (b:=m*(2*L)+(m*(2*L+2*N)+(3*m+3)*N)) ?_ ?_)
  · gcongr
    omega
  unfold expense
  exact le_of_eq (by ring)

theorem test_bound {c : Grid L → ℤ} {H : ℕ} (hc : ∀ i, |c i| ≤ 2^H) (hL : L*L ≤ 2^m)
    (hN : 2*L+2*N+6 ≤ 2^m) {r : ℕ} (hr : r ≤ N) :
    Sized (test F c r) (m + (H + expense m L N)) :=
  Sized.sum (fun i => (Sized.int (hc i)).mul (datum_bound F hN hr i)) (by simpa [Grid] using hL)

theorem exists_auxiliary [NumberField K] (hL : L*L ≤ 2^m) (hN : 2*L+2*N+6 ≤ 2^m)
    (hd : 6*Module.finrank ℚ K*N < L*L) :
    ∃ c : Grid L → ℤ, c ≠ 0 ∧ (∀ i, |c i| ≤ 2^(m+expense m L N+3)) ∧ ∀ r < N, test F c r = 0 := by
  let z := fun (i : Fin N) (j : Grid L) => datum (F.a:K) F.h F.d F.b (F.a:K) F.x F.y i.val j
  have hz (i : Fin N) (j : Grid L) : Sized (z i j) (m+expense m L N) :=
    (datum_bound F hN i.isLt.le j).mono (by omega)
  obtain ⟨c,hc,hc',he⟩ := exists_small_kernel z hz
    ((show Fintype.card (Grid L) ≤ 2^m by simpa [Grid] using hL).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    (by simpa [Grid] using hd)
  exact ⟨c,hc,hc',fun r hr => he ⟨r,hr⟩⟩

end
end ZilberPink.Schneider.ExpPeriod

namespace ZilberPink.Schneider.ExpPeriod

open Filter Set RatioLog
open scoped Topology
noncomputable section

/-- A regular base point on the scaled lattice, allowing ramification. -/
structure ScaledLattice where
  L : PeriodPair
  w : ℂ
  u : ℂ
  hw : w ≠ 0
  regular : u ∉ L.lattice

namespace ScaledLattice

variable (A : ScaledLattice)

def x (z : ℂ) := A.w^2*A.L.weierstrassP (A.u+A.w*z)
def y (z : ℂ) := A.w^3*A.L.derivWeierstrassP (A.u+A.w*z)
def h := -(A.L.g₂*A.w^4)/2

variable {z : ℂ}

theorem x_analytic (hz : A.u+A.w*z ∉ A.L.lattice) : AnalyticAt ℂ A.x z :=
  analyticAt_const.mul ((A.L.analyticOnNhd_weierstrassP _ hz).comp (f:=fun t:ℂ => A.u+A.w*t) (x:=z)
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)))

theorem y_analytic (hz : A.u+A.w*z ∉ A.L.lattice) : AnalyticAt ℂ A.y z :=
  analyticAt_const.mul ((A.L.analyticOnNhd_derivWeierstrassP _ hz).comp (f:=fun t:ℂ => A.u+A.w*t) (x:=z)
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)))

theorem x_deriv (hz : A.u+A.w*z ∉ A.L.lattice) : HasDerivAt A.x (A.y z) z := by
  have ht := ((hasDerivAt_id' z).const_mul A.w).const_add A.u
  have he := ((A.L.analyticOnNhd_weierstrassP _ hz).differentiableAt.hasDerivAt.comp z ht).const_mul (A.w^2)
  rw [A.L.deriv_weierstrassP] at he
  exact he.congr_deriv (by unfold y;ring)

private theorem y_deriv_of_ne (hz : A.u+A.w*z ∉ A.L.lattice) (hne : A.y z ≠ 0) :
    HasDerivAt A.y (6*A.x z ^ 2+A.h) z := by
  have hy := (A.y_analytic hz).differentiableAt.hasDerivAt
  have hx := A.x_deriv hz
  have ht : ContinuousAt (fun t : ℂ => A.u+A.w*t) z := by fun_prop
  have he : (fun z => A.y z ^ 2) =ᶠ[𝓝 z] (fun z => 4*A.x z ^ 3+2*A.h*A.x z-A.L.g₃*A.w^6) := by
    filter_upwards [ht.eventually (A.L.isClosed_lattice.isOpen_compl.mem_nhds hz)] with t ht
    simp only [x,y,h,mul_pow,A.L.derivWeierstrassP_sq _ ht]
    ring
  have hh := (hy.pow 2).unique
    (((((hx.pow 3).const_mul 4).add (hx.const_mul (2*A.h))).sub_const _).congr_of_eventuallyEq he)
  refine hy.congr_deriv ?_
  apply mul_left_cancel₀ hne
  norm_num at hh
  linear_combination hh / 2

theorem y_deriv (hz : A.u+A.w*z ∉ A.L.lattice) :
    HasDerivAt A.y (6*A.x z ^ 2+A.h) z := by
  have ht : ContinuousAt (fun t : ℂ => A.u+A.w*t) z := by fun_prop
  have hr := ht.eventually (A.L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hx := A.x_analytic hz
  have hy := A.y_analytic hz
  have hn : ∃ᶠ t in 𝓝 z, A.y t ≠ 0 := by
    by_contra! hn
    have he : analyticOrderAt (deriv A.x) z = ⊤ := analyticOrderAt_eq_top.mpr (by
      filter_upwards [hr,hn] with t ht he
      exact (A.x_deriv ht).deriv.trans he)
    have hv := hx.analyticOrderAt_deriv_add_one
    rw [he,top_add] at hv
    have h : ∀ᶠ t in 𝓝 z, A.x t = A.x z :=
      (analyticOrderAt_eq_top.mp hv.symm).mono fun t he => sub_eq_zero.mp he
    exact line_varies A.L A.hw (pow_ne_zero 2 A.hw) hz h
  have hc : ContinuousAt (fun t => 6*A.x t^2+A.h) z :=
    ((continuousAt_const.mul (hx.continuousAt.pow 2)).add continuousAt_const)
  have he : deriv A.y z = 6*A.x z^2+A.h := by
    by_contra he
    have ht := (hy.deriv.continuousAt.sub hc).eventually_ne (sub_ne_zero.mpr he)
    obtain ⟨t,hn,hr,ht⟩ := (hn.and_eventually (hr.and ht)).exists
    exact ht (sub_eq_zero.mpr (A.y_deriv_of_ne hr hn).deriv)
  exact hy.differentiableAt.hasDerivAt.congr_deriv he

end ScaledLattice

variable {a h d b x y v w z s : ℂ} {X Y U V : ℂ → ℂ}

private theorem deriv_increment {W : ℂ → ℂ} (hU : HasDerivAt U (s*x) z) (hV : HasDerivAt V (s*y) z)
    (hW : HasDerivAt W (s*w) z) (a h d : ℂ) (i j : ℕ) :
    HasDerivAt (fun t => increment a h d i j (U t) (V t) (W t)) (s*increment a h d i j x y w) z := by
  have hg := ((hV.const_mul 6).add (hW.const_mul h)).const_mul (j:ℂ)
  exact (((hU.const_mul ((i:ℂ)*a)).add hg).const_mul d).congr_deriv (by unfold increment; ring)

private theorem deriv_pair (hx : HasDerivAt X (s*d*a*Y z) z) (hy : HasDerivAt Y (s*d*(6*(X z)^2+h)) z) (i j : ℕ) :
    HasDerivAt (fun t => X t^i*Y t^j)
      (s*increment a h d i j (X z^(i-1)*Y z^(j+1)) (X z^(i+2)*Y z^(j-1)) (X z^i*Y z^(j-1))) z :=
  ((hx.pow i).mul (hy.pow j)).congr_deriv (by simp only [increment,pow_add,Pi.pow_apply]; ring)

private theorem deriv_flow (hx : HasDerivAt X (s*a*d*X z) z)
    (hu : HasDerivAt U (s*b*a*V z) z) (hv : HasDerivAt V (s*b*(6*(U z)^2+h)) z) (r i j k : ℕ) :
    HasDerivAt (fun t => flow a h d b (X t) (U t) (V t) r i j k)
      (s*flow a h d b (X z) (U z) (V z) (r+1) i j k) z := by
  induction r generalizing i j k with
  | zero =>
    have ht : HasDerivAt (fun t => X t^i) (s*a*d*i*X z^i) z := by
      refine (hx.pow i).congr_deriv ?_
      cases i <;> simp only [Nat.add_sub_cancel,pow_succ,Nat.cast_zero] <;> ring
    exact (ht.mul (deriv_pair hu hv j k)).congr_deriv (by simp only [flow,increment]; ring)
  | succ r ih =>
    have hl := (ih i j k).const_mul (a*d*i)
    have hr := deriv_increment (ih i (j-1) (k+1)) (ih i (j+2) (k-1)) (ih i j (k-1)) a h b j k
    exact (hl.add hr).congr_deriv (by
      conv_rhs => rw [flow]
      ring)

private theorem iterated_row {s : ℂ} {F : ℕ → ℂ → ℂ}
    (h : ∀ r, deriv (F r) =ᶠ[𝓝 0] (fun z => s*F (r+1) z)) (n r : ℕ) :
    iteratedDeriv n (F r) 0 = s^n*F (r+n) 0 := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',((h r).iteratedDeriv n).eq_of_nhds,iteratedDeriv_const_mul_field,ih,
      show r+1+n = r+(n+1) by omega,pow_succ',mul_assoc]

namespace ScaledLattice

variable (A : ScaledLattice)

def Xf (a β z : ℂ) := a*A.x (β*z)
def Yf (a β z : ℂ) := a*A.y (β*z)

private theorem dynamics {a d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0) (β : ℂ) :
    ∀ᶠ z in 𝓝 (0:ℂ),
      HasDerivAt (A.Xf a β) ((a*d)⁻¹ * (d*β) * a * A.Yf a β z) z ∧
      HasDerivAt (A.Yf a β) ((a*d)⁻¹ * (d*β) * (6*(A.Xf a β z)^2+a^2*A.h)) z := by
  have ht : Tendsto (fun z : ℂ => β*z) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun z : ℂ => β*z) 0 by fun_prop).tendsto
  have hi : Tendsto (fun z : ℂ => A.u+A.w*z) (𝓝 0) (𝓝 A.u) := by
    simpa using (show ContinuousAt (fun z : ℂ => A.u+A.w*z) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually (hi.eventually (A.L.isClosed_lattice.isOpen_compl.mem_nhds A.regular))]
    with z hz
  have he := (hasDerivAt_id' z).const_mul β
  constructor
  · refine (((A.x_deriv hz).comp z he).const_mul a).congr_deriv ?_
    unfold Yf
    field_simp [ha,hd]
  refine (((A.y_deriv hz).comp z he).const_mul a).congr_deriv ?_
  unfold Xf
  field_simp [ha,hd]

variable {n : ℕ}

theorem second : iteratedDeriv 2 A.x 0 = 6*A.x 0^2+A.h := by
  have hr := ExpPeriod.regular A.L A.regular A.w
  have he : deriv A.x =ᶠ[𝓝 0] A.y := hr.mono fun t ht => (A.x_deriv ht).deriv
  rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  exact (A.y_deriv hr.self_of_nhds).deriv

theorem iterate_single {a : ℂ} (ha : a ≠ 0) (n i j : ℕ) :
    flow a (a^2*A.h) 1 1 a (a*A.x 0) (a*A.y 0) n i j 0 =
      a^(n+i+j)*iteratedDeriv n (fun t => Complex.exp t ^ i * A.x t ^ j) 0 := by
  let F := fun r z => flow a (a^2*A.h) 1 (1*1) (a*Complex.exp z)
    (A.Xf a 1 z) (A.Yf a 1 z) r i j 0
  have he (r : ℕ) : deriv (F r) =ᶠ[𝓝 0] (fun z => (a*1)⁻¹*F (r+1) z) := by
    filter_upwards [A.dynamics ha one_ne_zero 1] with z hy
    have hx : HasDerivAt (fun t => a*Complex.exp t) ((a*1)⁻¹*a*1*(a*Complex.exp z)) z :=
      ((Complex.hasDerivAt_exp z).const_mul a).congr_deriv (by field_simp)
    exact (deriv_flow hx hy.1 hy.2 r i j 0).deriv
  have h₀ : F 0 = fun t => a^(i+j)*(Complex.exp t ^ i * A.x t ^ j) := by
    funext t
    simp only [F,flow,pow_zero,mul_one,Xf,one_mul,mul_pow,pow_add]
    ring
  have he' := iterated_row he n 0
  rw [Nat.zero_add,h₀,iteratedDeriv_const_mul_field] at he'
  simp only [F,Yf,Xf,mul_one,mul_zero,Complex.exp_zero] at he'
  rw [Nat.add_assoc,pow_add,mul_assoc,he',inv_pow,←mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ ha),one_mul]

end ScaledLattice

theorem half_period_jets (L : PeriodPair) {w u a : ℂ} (hw : w ≠ 0) (hu : u ∉ L.lattice)
    (hv : L.derivWeierstrassP u = 0) (ha : a ≠ 0) :
    let X := fun z : ℂ => w^2*L.weierstrassP (u+w*z)
    let h := -(L.g₂*w^4)/2
    iteratedDeriv 2 X 0 = 6*X 0^2+h ∧ ∀ n i j,
      flow a (a^2*h) 1 1 a (a*X 0) 0 n i j 0 =
        a^(n+i+j)*iteratedDeriv n (fun t => Complex.exp t ^ i * X t ^ j) 0 := by
  let A : ScaledLattice := ⟨L,w,u,hw,hu⟩
  have he : A.y 0 = 0 := by simp [ScaledLattice.y,A,hv]
  refine ⟨A.second,fun n i j => ?_⟩
  have h := A.iterate_single ha n i j
  rw [he,mul_zero] at h
  exact h

end
end ZilberPink.Schneider.ExpPeriod

namespace ZilberPink.Schneider.ExpPeriod

open Filter Set RatioLog
open scoped Topology
noncomputable section

/-- A regular base point on the scaled lattice, allowing ramification. -/
structure Germ where
  L : PeriodPair
  w : ℂ
  u : ℂ
  hw : w ≠ 0
  regular : u ∉ L.lattice
  alg_g : IsAlgebraic ℚ (L.g₂*w^4)
  alg_x : IsAlgebraic ℚ (w^2*L.weierstrassP u)
  alg_y : IsAlgebraic ℚ (w^3*L.derivWeierstrassP u)

namespace Germ

variable (A : Germ)

def x (z : ℂ) := A.w^2*A.L.weierstrassP (A.u+A.w*z)
def y (z : ℂ) := A.w^3*A.L.derivWeierstrassP (A.u+A.w*z)
def h := -(A.L.g₂*A.w^4)/2

def signal {L : ℕ} (c : Grid L → ℤ) (β z : ℂ) :=
  ∑ i, (c i:ℂ) * (Complex.exp z ^ i.1.val * A.x (β*z) ^ i.2.val)

variable {z : ℂ}

def toLattice : ScaledLattice := ⟨A.L,A.w,A.u,A.hw,A.regular⟩

theorem x_analytic (hz : A.u+A.w*z ∉ A.L.lattice) : AnalyticAt ℂ A.x z :=
  A.toLattice.x_analytic hz

theorem y_analytic (hz : A.u+A.w*z ∉ A.L.lattice) : AnalyticAt ℂ A.y z :=
  A.toLattice.y_analytic hz

theorem x_deriv (hz : A.u+A.w*z ∉ A.L.lattice) : HasDerivAt A.x (A.y z) z :=
  A.toLattice.x_deriv hz

theorem y_deriv (hz : A.u+A.w*z ∉ A.L.lattice) :
    HasDerivAt A.y (6*A.x z ^ 2+A.h) z :=
  A.toLattice.y_deriv hz

theorem analytic_signal {L : ℕ} (c : Grid L → ℤ) (β : ℂ) : AnalyticAt ℂ (A.signal c β) 0 := by
  have h : AnalyticAt ℂ (fun z => A.x (β*z)) 0 :=
    (A.x_analytic (by simpa using A.regular)).comp (analyticAt_const.mul analyticAt_id)
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul ((analyticAt_cexp.pow i.1.val).mul (h.pow i.2.val))

def Xf (a β z : ℂ) := a*A.x (β*z)
def Yf (a β z : ℂ) := a*A.y (β*z)

def trajectory {L : ℕ} (a d β : ℂ) (c : Grid L → ℤ) (r : ℕ) (z : ℂ) :=
  row a (a^2*A.h) d (d*β) (a*Complex.exp z) (A.Xf a β z) (A.Yf a β z) c r

variable {L : ℕ} (a d β : ℂ) (c : Grid L → ℤ)

theorem zero_trajectory : A.trajectory a d β c 0 = fun z => a^(2*L)*A.signal c β z := by
  funext z
  simp only [trajectory,row,datum,flow,pow_zero,mul_one,Xf,mul_pow,signal,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i.1.val+i.2.val ≤ 2*L := by have := i.1.isLt; have := i.2.isLt; omega
  have he : a^(2*L) = a^(2*L-(i.1.val+i.2.val))*(a^i.1.val*a^i.2.val) := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel h]
  rw [he]
  ring

theorem iterate (ha : a ≠ 0) (hd : d ≠ 0) (n : ℕ) :
    A.trajectory a d β c n 0 = (a*d)^n * (a^(2*L)*iteratedDeriv n (A.signal c β) 0) := by
  let s := (a*d)⁻¹
  have he (r : ℕ) : deriv (A.trajectory a d β c r) =ᶠ[𝓝 0] (fun z => s*A.trajectory a d β c (r+1) z) := by
    filter_upwards [A.toLattice.dynamics ha hd β] with z hy
    have hx : HasDerivAt (fun t => a*Complex.exp t) ((a*d)⁻¹*a*d*(a*Complex.exp z)) z :=
      ((Complex.hasDerivAt_exp z).const_mul a).congr_deriv (by field_simp [ha,hd])
    apply HasDerivAt.deriv
    unfold trajectory row
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h := deriv_flow (U:=A.Xf a β) (V:=A.Yf a β) (h:=a^2*A.h) hx hy.1 hy.2 r i.1.val i.2.val 0
    exact ((h.const_mul (a^(2*L-(i.1.val+i.2.val)))).const_mul (c i:ℂ)).congr_deriv (by unfold datum s; ring)
  have h := iterated_row he n 0
  rw [Nat.zero_add,zero_trajectory,iteratedDeriv_const_mul_field] at h
  rw [h,show s = (a*d)⁻¹ from rfl,inv_pow,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero ha hd)),one_mul]

end Germ

theorem cubic_center (L : PeriodPair) {w x : ℂ} (hw : w ≠ 0)
    (hg : IsAlgebraic ℚ (L.g₂*w^4)) (hh : IsAlgebraic ℚ (L.g₃*w^6))
    (hx : 4*x^3=L.g₂*w^4*x+L.g₃*w^6) :
    ∃ D : Germ, D.L=L ∧ D.w=w ∧ D.x 0=x ∧ D.y 0=0 := by
  let K := algebraicClosure ℚ ℂ
  let G : K := ⟨_,mem_algebraicClosure_iff.mpr hg⟩
  let H : K := ⟨_,mem_algebraicClosure_iff.mpr hh⟩
  let p := Polynomial.C (4:K)*Polynomial.X^3-Polynomial.C G*Polynomial.X-Polynomial.C H
  have hp : p ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (show 0 < p.natDegree by
    have hd : p.natDegree = 3 := by unfold p; compute_degree!
    omega)
  have hv : p.eval₂ (algebraMap K ℂ) x = 0 := by
    simp only [p,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,Polynomial.eval₂_C]
    rw [map_ofNat]
    change 4*x^3-L.g₂*w^4*x-L.g₃*w^6 = 0
    linear_combination hx
  have ha := Specialization.algebraic_root (fun y : K => mem_algebraicClosure_iff.mp y.property)
    p ((map_ne_zero (algebraMap K ℂ)).mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)) hv
  obtain ⟨u,hu,he⟩ := surjective L (x/w^2)
  have h₁ : w^2*L.weierstrassP u = x := by rw [he,mul_div_cancel₀ _ (pow_ne_zero _ hw)]
  have h₂ : w^3*L.derivWeierstrassP u = 0 := by
    apply sq_eq_zero_iff.mp
    rw [mul_pow,L.derivWeierstrassP_sq _ hu]
    rw [←h₁] at hx
    linear_combination hx
  let D : Germ := ⟨L,w,u,hw,hu,hg,h₁.symm ▸ ha,h₂.symm ▸ isAlgebraic_zero⟩
  exact ⟨D,rfl,rfl,by simpa [Germ.x,D] using h₁,by simpa [Germ.y,D] using h₂⟩

end
end ZilberPink.Schneider.ExpPeriod
