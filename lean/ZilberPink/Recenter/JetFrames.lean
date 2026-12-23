import ZilberPink.Recenter.Normalization
import ZilberPink.Recenter.Connection
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Covariance of a projective frame and its first derivatives
-/

/-!
## Field comparison of a varying normalized frame

Only Taylor coefficients at the center are compared. Field
automorphisms need not preserve the analytic topology.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open private First First.mk First.left First.right First.value First.slope
  First.add First.mul First.neg First.det First.inverse
  from ZilberPink.Recenter.Connection

namespace Normalize
open Matrix Filter
open scoped Topology
noncomputable section

variable {d r h : ℕ} {σ : ℂ ≃+* ℂ} {f g a b : Vec d → ℂ}

/-- Comparison of the value and differential, with holomorphic germs
on both sides. -/
structure Pair (σ : ℂ ≃+* ℂ) (f g : Vec d → ℂ) : Prop where
  left : AnalyticAt ℂ f 0
  right : AnalyticAt ℂ g 0
  value : σ (f 0) = g 0
  slope : ∀ u, σ (fderiv ℂ f 0 u) = fderiv ℂ g 0 (σ ∘ u)

namespace Pair

private theorem first (p : Pair σ f g) (u : Vec d) : First σ u f g :=
  First.mk p.left p.right p.value (p.slope u)

private theorem of_first (p : ∀ u, First σ u f g) : Pair σ f g :=
  ⟨First.left (p 0), First.right (p 0), First.value (p 0), fun u => First.slope (p u)⟩

theorem const {x y : ℂ} (hxy : σ x = y) : Pair σ (fun _ : Vec d => x) (fun _ => y) :=
  ⟨analyticAt_const, analyticAt_const, hxy, fun _ => by simp⟩

theorem refl (hf : AnalyticAt ℂ f 0) : Pair (RingEquiv.refl ℂ) f f :=
  ⟨hf, hf, rfl, fun _ => rfl⟩

theorem add (p : Pair σ f g) (q : Pair σ a b) :
    Pair σ (fun y => f y + a y) (fun y => g y + b y) :=
  of_first fun u => First.add (p.first u) (q.first u)

theorem mul (p : Pair σ f g) (q : Pair σ a b) :
    Pair σ (fun y => f y * a y) (fun y => g y * b y) :=
  of_first fun u => First.mul (p.first u) (q.first u)

theorem neg (p : Pair σ f g) : Pair σ (fun y => -f y) (fun y => -g y) :=
  of_first fun u => First.neg (p.first u)

theorem congr (p : Pair σ f g) (hf : f =ᶠ[𝓝 0] a) (hg : g =ᶠ[𝓝 0] b) : Pair σ a b := by
  refine ⟨p.left.congr hf, p.right.congr hg, ?_, ?_⟩
  · rw [← hf.self_of_nhds, ← hg.self_of_nhds, p.value]
  · intro u; rw [← hf.fderiv_eq, ← hg.fderiv_eq, p.slope]

variable {I : Type} {F G : I → Vec d → ℂ}

theorem sum (S : Finset I) (p : ∀ i ∈ S, Pair σ (F i) (G i)) :
    Pair σ (fun y => ∑ i ∈ S, F i y) (fun y => ∑ i ∈ S, G i y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const (d := d) (map_zero σ)
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      (p i (Finset.mem_insert_self ..)).add (ih fun j hj => p j (Finset.mem_insert_of_mem hj))

variable {C D : Vec d → Mat r} (p : ∀ i j, Pair σ (fun y => C y i j) (fun y => D y i j))

include p

theorem det : Pair σ (fun y => (C y).det) (fun y => (D y).det) :=
  of_first fun u => First.det (fun i j => (p i j).first u)

theorem det_ne_zero (hn : (C 0).det ≠ 0) : (D 0).det ≠ 0 := by
  rw [← (det p).value, map_ne_zero]
  exact hn

theorem inverse (hn : (C 0).det ≠ 0) (i j : Fin r) :
    Pair σ (fun y => (C y)⁻¹ i j) (fun y => (D y)⁻¹ i j) :=
  of_first fun u => First.inverse (fun i j => (p i j).first u) hn i j

end Pair

variable (A : Fin h → ℕ → ℚ) {c e : Vec d → ℕ → Vec r}
    (hc : ∀ n ≤ h*r, ∀ i, Pair σ (fun x => c x n i) (fun x => e x n i))

include hc

theorem pair_column (n : ℕ) (hn : n ≤ h*r) (a : Fin (h*r)) :
    Pair σ (fun x => column A (c x) n a) (fun x => column A (e x) n a) := by
  unfold column Pade.conv
  exact Pair.sum _ fun i _ => (Pair.const (map_ratCast σ _)).mul (hc _ ((Nat.sub_le _ _).trans hn) _)

theorem pair_system (i j : Fin (h*r)) :
    Pair σ (fun x => system A (c x) i j) (fun x => system A (e x) i j) :=
  pair_column A hc j j.isLt.le i

variable {A}

theorem pair_weight (hn : (system A (c 0)).det ≠ 0) (n : ℕ) :
    Pair σ (fun x => weight A (c x) n) (fun x => weight A (e x) n) := by
  by_cases h₀ : n = 0
  · subst n; simp only [weight_zero]; exact Pair.const (map_one σ)
  by_cases ht : h*r < n
  · simp only [weight_tail _ _ _ ht]; exact Pair.const (map_zero σ)
  let k : Fin (h*r) := ⟨h*r - n, by omega⟩
  have hk : h*r - k.val = n := Nat.sub_sub_self (not_lt.mp ht)
  simp only [← hk, weight_pos, solution, mulVec, dotProduct, Pi.neg_apply]
  exact Pair.sum _ fun j _ => (Pair.inverse (pair_system A hc) hn k j).mul
    (pair_column A hc _ le_rfl j).neg

theorem pair_jet (hn : (system A (c 0)).det ≠ 0) (n : ℕ) (ht : n ≤ h*r) (i : Fin r) :
    Pair σ (fun x => jet A (c x) n i) (fun x => jet A (e x) n i) :=
  Pair.sum (Finset.range (n+1)) fun j _ => (pair_weight hc hn j).mul (hc _ ((Nat.sub_le n j).trans ht) i)

theorem pair_frame (hn : (system A (c 0)).det ≠ 0) {p : Fin r → ℕ} (hp : ∀ i, p i ≤ h*r)
    (i j : Fin r) : Pair σ (fun x => frame A (c x) p i j) (fun x => frame A (e x) p i j) :=
  pair_jet hc hn (p j) (hp j) i

end
end Normalize
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Spanning a holomorphic germ with coefficients on one polynomial arc

Linear tests of the germ form a finite-dimensional family. The
decreasing kernels of finite Taylor tests stabilize. The encoding
arc recovers those tests from finitely many of its coefficients.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.Normalize

open Matrix Filter Finset
open scoped Topology
noncomputable section

variable {d r : ℕ} (N : ℕ)

def probe (f : Vec d → ℂ) (n : ℕ) (y : Vec d) : ℂ :=
  OrbitDescent.Jet.coeff (fun t => f (y + arc d N t)) n

def arcCoeff (f : Vec d → Vec r) (y : Vec d) (n : ℕ) : Vec r :=
  fun i => probe N (fun t => f t i) n y

@[simp] theorem probe_zero (f : Vec d → ℂ) (y : Vec d) : probe N f 0 y = f y := by
  simp [probe, OrbitDescent.Jet.coeff]

@[simp] theorem arcCoeff_zero (f : Vec d → Vec r) (y : Vec d) : arcCoeff N f y 0 = f y := by
  ext i
  exact probe_zero N _ y

theorem arcCoeff_shift (f : Vec d → Vec r) (x y : Vec d) :
    arcCoeff N (fun t => f (x+t)) y = arcCoeff N f (x+y) := by
  ext n i; simp only [arcCoeff, probe, add_assoc]

private theorem along {f : Vec d → ℂ} {y : Vec d} (hf : AnalyticAt ℂ f y) :
    AnalyticAt ℂ (fun t => f (y + arc d N t)) 0 :=
  hf.comp_of_eq (analyticAt_const.add (arc_analytic d N 0)) (by simp)

theorem probe_dot {f : Vec d → Vec r} {y : Vec d} (hf : AnalyticAt ℂ f y) (w : Vec r) (n : ℕ) :
    probe N (fun t => w ⬝ᵥ f t) n y = w ⬝ᵥ arcCoeff N f y n := by
  unfold probe dotProduct
  rw [FrameTaylor.coeff_sum _ _ (fun i _ =>
    analyticAt_const.fun_mul (along N (analyticAt_pi_iff.mp hf i)))]
  apply sum_congr rfl
  intro i _
  simpa only [FrameTaylor.scaled, one_pow, one_mul, arcCoeff, probe] using
    FrameTaylor.scaled_const_mul 1 (w i) (fun t => f (y + arc d N t) i) n

variable {f : Vec d → Vec r}

/-- Every sufficiently high encoding order recovers the full span
within the corresponding finite coefficient bound. -/
theorem eventually_span_arc (hf : AnalyticAt ℂ f 0)
    (hs : ∀ L : Submodule ℂ (Vec r), (∀ᶠ t in 𝓝 0, f t ∈ L) → L = ⊤) :
    ∀ᶠ N : ℕ in atTop, Submodule.span ℂ (arcCoeff N f 0 '' Set.Iic (length d N)) = ⊤ := by
  classical
  let T : Vec r →ₗ[ℂ] (Vec d → ℂ) :=
    { toFun := fun w t => w ⬝ᵥ f t
      map_add' := by intros; ext; exact add_dotProduct ..
      map_smul' := by intros; ext; exact smul_dotProduct .. }
  have ha (w) : AnalyticAt ℂ (T w) 0 := by
    change AnalyticAt ℂ (fun t => ∑ i, w i * f t i) 0
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_pi_iff.mp hf i)
  let W := Jets.vanishing T
  have hex : ∃ a : ℕ, ∃ k : ℕ, Module.finrank ℂ (W k) = a := ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  have hw (j : ℕ) : W k ≤ W j := by
    rcases le_total j k with h | h
    · exact Jets.vanishing_antitone T h
    exact (Submodule.eq_of_le_of_finrank_le (Jets.vanishing_antitone T h)
      (hk.le.trans (Nat.find_min' hex ⟨j, rfl⟩))).ge
  filter_upwards [eventually_ge_atTop k] with m hm
  let L := Submodule.span ℂ (arcCoeff m f 0 '' Set.Iic (length d m))
  apply top_unique
  intro v _
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L v).mp
  intro B hB
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℂ (Fin r)).surjective B
  have hz (n : ℕ) (hn : n ≤ length d m) :
      iteratedDeriv n (T w ∘ arc d m) 0 / n.factorial = 0 := by
    have he : w ⬝ᵥ arcCoeff m f 0 n = 0 := (Submodule.mem_dualAnnihilator _).mp hB _
      (Submodule.subset_span ⟨n, hn, rfl⟩)
    rw [← probe_dot m hf] at he
    simpa only [probe, OrbitDescent.Jet.coeff, zero_add] using he
  have ht : w ∈ W k := by
    apply (Jets.vanishing_iff_lines (ha w)).mpr
    intro j hj u
    rw [line_eq (ha w) u (hj.le.trans hm), sum_eq_zero, mul_zero]
    intro a ha'
    rw [hz _ (order_le ((mem_finsuppAntidiag.mp ha').1.le.trans (hj.le.trans hm))), zero_mul]
  have he : ∀ᶠ t in 𝓝 0, T w t = 0 := by
    apply OrbitDescent.Jet.germ_of_directions (ha w)
    intro u _
    apply Fuchsian.FilteredLine.DifferentialTests.germ_zero (OrbitDescent.Jet.along_analytic (ha w) u)
    exact fun j => (Jets.vanishing_iff_lines (ha w)).mp (hw (j+1) ht) j (Nat.lt_succ_self j) u
  let K := ((dotProductEquiv ℂ (Fin r)) w).ker
  have heq : K = ⊤ := hs K he
  exact (show v ∈ K by rw [heq]; exact Submodule.mem_top)

theorem exists_arc_frame (hf : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0)
    (hs : ∀ L : Submodule ℂ (Vec r), (∀ᶠ t in 𝓝 0, f t ∈ L) → L = ⊤) :
    ∃ (N h : ℕ) (A : Fin h → ℕ → ℚ) (p : Fin r → ℕ),
      (system A (arcCoeff N f 0)).det ≠ 0 ∧ (∀ i, p i ≤ h*r) ∧ (frame A (arcCoeff N f 0) p).det ≠ 0 := by
  obtain ⟨m, hm⟩ := (eventually_span_arc hf hs).exists
  exact ⟨m, _, exists_frame (by simpa using hn) hm⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter.Normalize

/-!
## Values and derivatives of moving arc coefficients

Regard a polynomial arc as a straight line in one extra variable.
This reduces mixed derivatives at the moving center to the
directional derivative comparison for straight lines.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.Normalize

open Function FrameConjugate
noncomputable section

variable {d : ℕ} (N : ℕ) {σ : ℂ ≃+* ℂ}

private def start : Vec d →L[ℂ] Vec (d+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => Fin.cons 0 y
      map_add' := by intros; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := by intros; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

private def axis (d : ℕ) : Vec (d+1) := Fin.cons 1 0

private def bend (z : Vec (d+1)) : Vec d := Fin.tail z + arc d N (z 0)

private theorem bend_zero : bend N (0 : Vec (d+1)) = 0 := by ext; simp [bend, Fin.tail]

private theorem bend_analytic : AnalyticAt ℂ (bend N) (0 : Vec (d+1)) :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_id i.succ).add
    ((analyticAt_pi_iff.mp analyticAt_id 0).pow _)

private theorem bend_start (y : Vec d) (t : ℂ) :
    bend N (start y + t • axis d) = y + arc d N t := by
  change bend N (Fin.cons 0 y + t • axis d) = _
  ext i
  simp [bend, axis, Fin.tail]

private theorem axis_map : σ ∘ axis d = axis d := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [axis]

private theorem start_map (u : Vec d) : σ ∘ start u = start (σ ∘ u) := by
  change σ ∘ Fin.cons 0 u = Fin.cons 0 (σ ∘ u)
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem probe_eq (f : Vec d → ℂ) (n : ℕ) :
    probe N f n = coeff (axis d) (f ∘ bend N) n ∘ start := by
  ext y
  simp only [probe, coeff, OrbitDescent.Jet.coeff, comp_apply, bend_start]

theorem probe_analytic {f : Vec d → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    AnalyticAt ℂ (probe N f n) 0 := by
  rw [probe_eq]
  have ha := hf.comp_of_eq (bend_analytic N) (bend_zero N)
  exact (coeff_analytic _ ha n).comp_of_eq (start.analyticAt 0) (map_zero start)

private theorem probe_derivative {f : Vec d → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) (u : Vec d) :
    fderiv ℂ (probe N f n) 0 u = fderiv ℂ (coeff (axis d) (f ∘ bend N) n) 0 (start u) := by
  rw [probe_eq]
  have ha := hf.comp_of_eq (bend_analytic N) (bend_zero N)
  have hc := (coeff_analytic (axis d) ha n).differentiableAt
  have he := fderiv_comp (0 : Vec d) (show DifferentiableAt ℂ _ (start 0) by rw [map_zero]; exact hc)
    start.differentiableAt
  rw [he, map_zero, ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply]

theorem pair_probe {f g : Vec d → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hj : ∀ (v : Vec d) k, σ (iteratedDeriv k (fun t : ℂ => f (t • v)) 0) =
      iteratedDeriv k (fun t : ℂ => g (t • (σ ∘ v))) 0) (n : ℕ) :
    Pair σ (probe N f n) (probe N g n) := by
  have ha := hf.comp_of_eq (bend_analytic N) (bend_zero N)
  have hb := hg.comp_of_eq (bend_analytic N) (bend_zero N)
  have hv (v : Vec (d+1)) (k : ℕ) :
      σ (iteratedDeriv k (fun t : ℂ => (f ∘ bend N) (t • v)) 0) =
        iteratedDeriv k (fun t : ℂ => (g ∘ bend N) (t • (σ ∘ v))) 0 := by
    let x := fun t : ℂ => bend N (t • v)
    let y := fun t : ℂ => bend N (t • (σ ∘ v))
    have hxy (i : Fin d) : Related σ (k+1) (fun t => x t i) (fun t => y t i) :=
      (Related.id.mul (Related.const (v i.succ))).add
        ((Related.id.mul (Related.const (v 0))).pow (exponent d N i))
    exact analytic_path hf hg (fun w j _ => hj w j) hxy (by simp [bend_zero]) (by simp [bend_zero])
  refine ⟨probe_analytic N hf n, probe_analytic N hg n, ?_, fun u => ?_⟩
  · have he := hv (axis d) n
    rw [axis_map] at he
    simp only [probe_eq, comp_apply, map_zero, coeff, zero_add, map_div₀, map_natCast]
    exact congrArg (· / (n.factorial:ℂ)) he
  · rw [probe_derivative N hf, probe_derivative N hg, coeff_fderiv_map _ ha hb hv, axis_map, start_map]

end
end ZilberPink.Coordinates.FlagJets.Recenter.Normalize

/-!
## Local projective frames in arbitrary rank

The same rational row data work at nearby centers, under constant
changes of coordinates and under field comparison of the Taylor data.
An arbitrary pointwise proportionality of lifts is sufficient since
a unit multiplier can be recovered in a coordinate nonzero at the center.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.Normalize

open Matrix Filter
open scoped Topology
noncomputable section

variable {d r s : ℕ} (N : ℕ) {f g : Vec d → Vec r} {b : Vec d → ℂ} {y : Vec d}

theorem arcCoeff_linear (T : Matrix (Fin s) (Fin r) ℂ) (hf : AnalyticAt ℂ f y) (n : ℕ) :
    arcCoeff N (fun t => T *ᵥ f t) y n = T *ᵥ arcCoeff N f y n := by
  ext i
  exact probe_dot N hf (T i) n

theorem arcCoeff_congr (he : f =ᶠ[𝓝 y] g) : arcCoeff N f y = arcCoeff N g y := by
  ext n i
  have hz : Tendsto (fun t : ℂ => y + arc d N t) (𝓝 0) (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (arc_tendsto d N)
  have h : (fun t => f (y + arc d N t) i) =ᶠ[𝓝 0] fun t => g (y + arc d N t) i :=
    (hz.eventually he).mono fun _ hh => congrFun hh i
  simp only [arcCoeff, probe, OrbitDescent.Jet.coeff, h.iteratedDeriv_eq]

theorem arcCoeff_smul (hf : AnalyticAt ℂ f y) (hb : AnalyticAt ℂ b y) (n : ℕ) :
    arcCoeff N (fun t => b t • f t) y n = multiply (fun k => probe N b k y) (arcCoeff N f y) n := by
  ext i
  have h : AnalyticAt ℂ (fun t : ℂ => y + arc d N t) 0 := analyticAt_const.add (arc_analytic d N 0)
  have ha := hb.comp_of_eq h (by simp)
  have hc := (analyticAt_pi_iff.mp hf i).comp_of_eq h (by simp)
  simpa only [FrameTaylor.scaled, one_pow, one_mul, probe, arcCoeff, multiply, Pade.conv, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply] using FrameTaylor.scaled_mul 1 ha hc n

theorem arcCoeff_change (T : Mat r) (hf : AnalyticAt ℂ f y) (hb : AnalyticAt ℂ b y)
    (he : g =ᶠ[𝓝 y] fun t => b t • (T *ᵥ f t)) (n : ℕ) :
    arcCoeff N g y n = T *ᵥ multiply (fun k => probe N b k y) (arcCoeff N f y) n := by
  have hg : g =ᶠ[𝓝 y] fun t => T *ᵥ (b t • f t) := he.mono fun _ ht => ht.trans (mulVec_smul ..).symm
  have h : AnalyticAt ℂ (fun t => b t • f t) y := hb.smul hf
  rw [arcCoeff_congr N hg, arcCoeff_linear N T h, arcCoeff_smul N hf hb]

/-- A fixed arc, rational equations and selected column orders. -/
structure FrameData (r : ℕ) where
  N : ℕ
  h : ℕ
  A : Fin h → ℕ → ℚ
  p : Fin r → ℕ
  bound : ∀ i, p i ≤ h*r

namespace FrameData
variable (R : FrameData r)

def equations (f : Vec d → Vec r) (y : Vec d) : Mat (R.h*r) := system R.A (arcCoeff R.N f y)

def field (f : Vec d → Vec r) (y : Vec d) : Mat r := frame R.A (arcCoeff R.N f y) R.p

def Valid (f : Vec d → Vec r) : Prop := (R.equations f 0).det ≠ 0 ∧ (R.field f 0).det ≠ 0

theorem exists_valid (hf : AnalyticAt ℂ f 0) (hn : f 0 ≠ 0)
    (hs : ∀ L : Submodule ℂ (Vec r), (∀ᶠ t in 𝓝 0, f t ∈ L) → L = ⊤) :
    ∃ R : FrameData r, R.Valid f := by
  obtain ⟨N, h, A, p, ha, hp, hb⟩ := exists_arc_frame hf hn hs
  exact ⟨⟨N, h, A, p, hp⟩, ha, hb⟩

theorem equations_shift (f : Vec d → Vec r) (y : Vec d) :
    R.equations (fun t => f (y+t)) = fun t => R.equations f (y+t) := by
  funext t
  rw [equations, arcCoeff_shift]
  rfl

theorem field_shift (f : Vec d → Vec r) (y : Vec d) :
    R.field (fun t => f (y+t)) = fun t => R.field f (y+t) := by
  funext t
  rw [field, arcCoeff_shift]
  rfl

variable {R}

theorem Valid.compare {σ : ℂ ≃+* ℂ} (hv : R.Valid f) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hj : ∀ i (v : Vec d) k, σ (iteratedDeriv k (fun t : ℂ => f (t • v) i) 0) =
      iteratedDeriv k (fun t : ℂ => g (t • (σ ∘ v)) i) 0) :
    R.Valid g ∧ ∀ i j, Pair σ (fun t => R.field f t i j) (fun t => R.field g t i j) := by
  have hc (n : ℕ) (_ : n ≤ R.h*r) (i : Fin r) :
      Pair σ (fun t => arcCoeff R.N f t n i) (fun t => arcCoeff R.N g t n i) :=
    pair_probe R.N (analyticAt_pi_iff.mp hf i) (analyticAt_pi_iff.mp hg i) (hj i) n
  have ha := pair_system R.A hc
  have hb := pair_frame hc hv.1 R.bound
  exact ⟨⟨Pair.det_ne_zero ha hv.1, Pair.det_ne_zero hb hv.2⟩, hb⟩

theorem Valid.analytic (hv : R.Valid f) (hf : AnalyticAt ℂ f 0) (i j : Fin r) :
    AnalyticAt ℂ (fun t => R.field f t i j) 0 :=
  ((hv.compare (σ := RingEquiv.refl ℂ) hf hf (fun _ _ _ => rfl)).2 i j).left

theorem Valid.nearby (hv : R.Valid f) (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ y in 𝓝 0, R.Valid (fun t => f (y+t)) := by
  have hc (n : ℕ) (_ : n ≤ R.h*r) (i : Fin r) :
      Pair (RingEquiv.refl ℂ) (fun t => arcCoeff R.N f t n i) (fun t => arcCoeff R.N f t n i) :=
    Pair.refl (probe_analytic R.N (analyticAt_pi_iff.mp hf i) n)
  have ha (i j) : AnalyticAt ℂ (fun y => R.equations f y i j) 0 := (pair_system R.A hc i j).left
  filter_upwards [(analytic_det_frame ha).continuousAt.eventually_ne hv.1,
    (analytic_det_frame (hv.analytic hf)).continuousAt.eventually_ne hv.2] with y hy hz
  simp only [Valid, equations_shift, field_shift, add_zero]
  exact ⟨hy, hz⟩

theorem Valid.change (hv : R.Valid f) (hf : AnalyticAt ℂ f 0) (hb : AnalyticAt ℂ b 0)
    (hn : b 0 ≠ 0) {T : Mat r} (hT : T.det ≠ 0)
    (he : g =ᶠ[𝓝 0] fun t => b t • (T *ᵥ f t)) :
    R.Valid g ∧ R.field g =ᶠ[𝓝 0] fun t => b t • (T * R.field f t) := by
  have hc (n : ℕ) (_ : n ≤ R.h*r) := arcCoeff_change R.N T hf hb he n
  have h₀ : probe R.N b 0 0 ≠ 0 := by simpa using hn
  have hg : (R.equations g 0).det ≠ 0 := change_system hv.1 hT h₀ hc
  have heq : R.field g =ᶠ[𝓝 0] fun t => b t • (T * R.field f t) := by
    filter_upwards [hf.eventually_analyticAt, hb.eventually_analyticAt, hb.continuousAt.eventually_ne hn,
      hv.nearby hf, eventually_eventually_nhds.mpr he] with y hf' hb' hn' hv' he'
    have hs : (R.equations f y).det ≠ 0 := by simpa only [equations_shift, add_zero] using hv'.1
    have h₀' : probe R.N b 0 y ≠ 0 := by simpa using hn'
    have hh := change_frame hs hT h₀' (fun n _ => arcCoeff_change R.N T hf' hb' he' n) R.bound
    change R.field g y = probe R.N b 0 y • (T * R.field f y) at hh
    rwa [probe_zero] at hh
  refine ⟨⟨hg, ?_⟩, heq⟩
  rw [heq.self_of_nhds, det_smul, det_mul]
  exact mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero hT hv.2)

theorem Valid.proportional (hv : R.Valid f) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hn : f 0 ≠ 0) {T : Mat r} (hT : T.det ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, ∃ b : ℂ, b ≠ 0 ∧ g t = b • (T *ᵥ f t)) :
    R.Valid g ∧ ∃ b : Vec d → ℂ, AnalyticAt ℂ b 0 ∧ b 0 ≠ 0 ∧
      R.field g =ᶠ[𝓝 0] fun t => b t • (T * R.field f t) := by
  obtain ⟨i, hi⟩ : ∃ i, (T *ᵥ f 0) i ≠ 0 := by
    by_contra! h
    have hz := congrArg T⁻¹.mulVec (show T *ᵥ f 0 = 0 from funext h)
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT), one_mulVec, mulVec_zero] at hz
    exact hn hz
  let b := fun t => g t i / (T *ᵥ f t) i
  have ha : AnalyticAt ℂ (fun t => (T *ᵥ f t) i) 0 := by
    change AnalyticAt ℂ (fun t => ∑ j, T i j * f t j) 0
    exact Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (analyticAt_pi_iff.mp hf j)
  have hb : AnalyticAt ℂ b 0 := (analyticAt_pi_iff.mp hg i).div ha hi
  have hp : ∀ᶠ t in 𝓝 0, b t ≠ 0 ∧ g t = b t • (T *ᵥ f t) := by
    filter_upwards [he, ha.continuousAt.eventually_ne hi] with t ht hk
    obtain ⟨a, ha', he'⟩ := ht
    have h : b t = a := by simp [b, he', hk]
    rw [h]; exact ⟨ha', he'⟩
  obtain ⟨hg', hcomp⟩ := hv.change hf hb hp.self_of_nhds.1 hT (hp.mono fun _ h => h.2)
  exact ⟨hg', b, hb, hp.self_of_nhds.1, hcomp⟩

end FrameData
end
end ZilberPink.Coordinates.FlagJets.Recenter.Normalize

/-!
## Comparing endomorphisms in a projective frame

Two lifts have conjugate Taylor data. A constant map identifies
their lines pointwise. On endomorphisms the two scalar ambiguities
cancel, giving comparison of both values and first derivatives in
the original normalized frame.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.Normalize

open Matrix Filter
open scoped Topology
noncomputable section

variable {d r : ℕ} {σ : ℂ ≃+* ℂ}

theorem Pair.matrix_mul {A B C D : Vec d → Mat r}
    (ha : ∀ i j, Pair σ (fun t => A t i j) (fun t => B t i j))
    (hc : ∀ i j, Pair σ (fun t => C t i j) (fun t => D t i j)) (i j : Fin r) :
    Pair σ (fun t => (A t * C t) i j) (fun t => (B t * D t) i j) :=
  Pair.sum Finset.univ fun k _ => (ha i k).mul (hc k j)

namespace FrameData

variable (R : FrameData r) {f g h : Vec d → Vec r} {T D D' : Mat r}

def read (f : Vec d → Vec r) (D : Mat r) (y : Vec d) : Mat r :=
  (R.field f y)⁻¹ * D * R.field f y

theorem read_shift (f : Vec d → Vec r) (D : Mat r) (y : Vec d) :
    R.read (fun t => f (y+t)) D = fun t => R.read f D (y+t) := by
  funext t
  simp only [read, field_shift]

variable {R}

theorem Valid.read_analytic (hv : R.Valid f) (hf : AnalyticAt ℂ f 0) (D : Mat r) (i j : Fin r) :
    AnalyticAt ℂ (fun t => R.read f D t i j) 0 :=
  analytic_mul_frame
    (analytic_mul_frame (analytic_inverse_frame (hv.analytic hf) hv.2) (B := fun _ => D)
      (fun _ _ => analyticAt_const)) (hv.analytic hf) i j

private theorem conjugate_eq {U F : Mat r} (hu : U.det ≠ 0) (hd : D * U = U * D') :
    (U*F)⁻¹ * D * (U*F) = F⁻¹ * D' * F := by
  rw [Matrix.mul_inv_rev]
  simp only [mul_assoc]
  rw [← mul_assoc D, hd, mul_assoc U, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu)]

theorem Valid.read_transport (hv : R.Valid f) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hn : f 0 ≠ 0) (hT : T.det ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, ∃ b : ℂ, b ≠ 0 ∧ T *ᵥ g t = b • f t) (hd : D' * T = T * D) :
    R.Valid g ∧ R.read g D =ᶠ[𝓝 0] R.read f D' := by
  have ht := isUnit_iff_ne_zero.mpr hT
  have hi : T⁻¹.det ≠ 0 := by simp [det_nonsing_inv, hT]
  have hk : D * T⁻¹ = T⁻¹ * D' := by
    have h := congrArg (fun A : Mat r => T⁻¹ * A * T⁻¹) hd
    dsimp only at h
    rw [← mul_assoc T⁻¹ T, nonsing_inv_mul _ ht, one_mul, mul_assoc T⁻¹, mul_assoc D',
      mul_nonsing_inv _ ht, mul_one] at h
    exact h.symm
  have he' : ∀ᶠ t in 𝓝 0, ∃ b : ℂ, b ≠ 0 ∧ g t = b • (T⁻¹ *ᵥ f t) := by
    filter_upwards [he] with t ht'
    obtain ⟨b, hb, ht'⟩ := ht'
    refine ⟨b, hb, ?_⟩
    rw [← mulVec_smul, ← ht', mulVec_mulVec, nonsing_inv_mul _ ht, one_mulVec]
  obtain ⟨hg', b, hb, hb', heq⟩ := hv.proportional hf hg hn hi he'
  refine ⟨hg', ?_⟩
  filter_upwards [hb.continuousAt.eventually_ne hb', heq] with t hbt hgt
  rw [read, read, hgt, ← smul_mul_assoc]
  apply conjugate_eq
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ hbt) hi
  · rw [mul_smul_comm, smul_mul_assoc, hk]

theorem Valid.pair_read (hv : R.Valid f) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hh : AnalyticAt ℂ h 0) (hn : f 0 ≠ 0) (hT : T.det ≠ 0)
    (hj : ∀ i (v : Vec d) k, σ (iteratedDeriv k (fun t : ℂ => g (t • v) i) 0) =
      iteratedDeriv k (fun t : ℂ => h (t • (σ ∘ v)) i) 0)
    (he : ∀ᶠ t in 𝓝 0, ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ g t = a • f t ∧ T *ᵥ h t = b • f t)
    (hd : D' * T = T * D.map σ) (i j : Fin r) :
    Pair σ (fun t => R.read f D t i j) (fun t => R.read f D' t i j) := by
  have he₁ : ∀ᶠ t in 𝓝 0, ∃ a : ℂ, a ≠ 0 ∧ (1 : Mat r) *ᵥ g t = a • f t := by
    filter_upwards [he] with t ht
    obtain ⟨a, _, ha, _, ht, _⟩ := ht
    exact ⟨a, ha, (one_mulVec _).trans ht⟩
  have he₂ : ∀ᶠ t in 𝓝 0, ∃ b : ℂ, b ≠ 0 ∧ T *ᵥ h t = b • f t :=
    he.mono fun _ ⟨_, b, _, hb, _, ht⟩ => ⟨b, hb, ht⟩
  obtain ⟨vg, eg⟩ := hv.read_transport hf hg hn (by simp) he₁ (show D * 1 = 1 * D by simp)
  obtain ⟨_, eh⟩ := hv.read_transport hf hh hn hT he₂ hd
  obtain ⟨_, hp⟩ := vg.compare hg hh hj
  have hD (a b : Fin r) : Pair σ (fun _ : Vec d => D a b) (fun _ => D.map σ a b) :=
    Pair.const rfl
  have ha : Pair σ (fun t => R.read g D t i j) (fun t => R.read h (D.map σ) t i j) :=
    Pair.matrix_mul (Pair.matrix_mul (Pair.inverse hp vg.2) hD) hp i j
  exact ha.congr (eg.mono fun _ h => congrArg (fun A : Mat r => A i j) h)
    (eh.mono fun _ h => congrArg (fun A : Mat r => A i j) h)

end FrameData
end
end ZilberPink.Coordinates.FlagJets.Recenter.Normalize
