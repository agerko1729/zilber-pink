import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import ZilberPink.FlagJets.Preservation
import ZilberPink.FrameConjugateTaylor

/-!
# Comparison of Taylor coefficients along analytic paths
-/

/-!
## Comparing a normalized flag in one fixed marking

The chart center can differ from the marking. Composing an analytic
chart with a pointed analytic map leaves the central basis unchanged.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Filter Matrix
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {α β : Type} [NormedAddCommGroup α] [NormedSpace ℂ α]
    [NormedAddCommGroup β] [NormedSpace ℂ β]

/-- A normalized flag above a parameter germ, in the indicated marking. -/
structure Chart (V : Variation M r) (x : X) (f : α → X) (C : Mat r) (F : α → Mat r) : Prop where
  basis : C.det ≠ 0
  analytic : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0
  zero : F 0 = 1
  flags : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 ∧ (∀ i j, V.label j ≤ V.label i → F t i j = (1 : Mat r) i j) ∧
    ∀ q, step V.label (C * F t) q = step V.label (V.H x (f t)) q

variable {V : Variation M r} {x : X} {f f' : α → X} {C : Mat r} {F : α → Mat r}

theorem Chart.at_zero (h : Chart V x f C F) (q : ℤ) :
    step V.label C q = step V.label (V.H x (f 0)) q := by
  simpa only [h.zero, mul_one] using h.flags.self_of_nhds.2.2 q

theorem Chart.congr (h : Chart V x f C F) (he : f =ᶠ[𝓝 0] f') :
    Chart V x f' C F := by
  refine ⟨h.basis, h.analytic, h.zero, ?_⟩
  filter_upwards [h.flags, he] with t ht ht'
  rwa [← ht']

theorem Chart.comp (h : Chart V x f C F) {g : β → α}
    (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) : Chart V x (f ∘ g) C (F ∘ g) :=
  ⟨h.basis, fun i j => (h.analytic i j).comp_of_eq hg h₀, by simp [h₀, h.zero],
    (h₀ ▸ hg.continuousAt.tendsto).eventually h.flags⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Prescribing the jet of a polynomial path

The path starts at zero and ends at the offset y. Its last term
corrects the value at zero without changing the required derivatives
at one. A rational scale makes the formula commute with field maps.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Function Set Filter
open scoped Topology
noncomputable section

variable {d k : ℕ} (N : ℕ) (ρ : ℚ) (y : Vec d)

def path (t : ℂ) : Vec d :=
  y + arc d N (ρ * (t - 1)) - (1 - t) ^ (length d N + 1) • (y + arc d N (-ρ))

def poly (i : Fin d) : Polynomial ℂ :=
  Polynomial.C (y i) + (Polynomial.C (ρ : ℂ) * (Polynomial.X - 1)) ^ exponent d N i -
    (1 - Polynomial.X) ^ (length d N + 1) * Polynomial.C (y i + arc d N (-ρ) i)

@[simp] theorem eval_poly (i : Fin d) (t : ℂ) :
    (poly N ρ y i).eval t = path N ρ y t i := by
  simp [poly, path, arc, mul_add]

@[simp] theorem path_zero : path N ρ y 0 = 0 := by simp [path]

@[simp] theorem path_one : path N ρ y 1 = y := by simp [path]

theorem path_map (σ : ℂ →+* ℂ) (t : ℂ) :
    σ ∘ path N ρ y t = path N ρ (σ ∘ y) (σ t) := by
  ext i
  simp [path, arc, map_ratCast]

theorem path_analytic (t : ℂ) : AnalyticAt ℂ (path N ρ y) t := by
  apply analyticAt_pi_iff.mpr
  intro i
  simp only [← eval_poly]
  simpa only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id, id_eq] using
    (analyticAt_id (𝕜 := ℂ) (z := t)).aeval_polynomial (poly N ρ y i)

theorem poly_map (σ : ℂ →+* ℂ) (i : Fin d) :
    (poly N ρ y i).map σ = poly N ρ (σ ∘ y) i := by
  simp [poly, arc, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_ratCast]

private theorem scale_derivative {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (z : ℂ) (k : ℕ) :
    iteratedDeriv k (fun t => G (z * t)) 0 = z^k * iteratedDeriv k G 0 := by
  obtain ⟨s, hs⟩ := hG
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have hh : HasFPowerSeriesAt G s (L 0) := by rwa [map_zero]
  obtain ⟨_, h⟩ := hh.compContinuousLinearMap
  have ht := h.factorial_smul 1 k
  change k.factorial • s k (fun _ => (1 : ℂ) * z) = iteratedDeriv k (fun t => G (t*z)) 0 at ht
  simp only [mul_comm _ z] at ht
  obtain ⟨_, hp⟩ := hs
  rw [← ht, hp.factorial_smul, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp

private theorem jet_comp {f g : ℂ → Vec d} {F : Vec d → ℂ} (hf : AnalyticAt ℂ f 1)
    (hg : AnalyticAt ℂ g 1) (hF : AnalyticAt ℂ F (f 1))
    (h : ∀ j ≤ k, iteratedDeriv j f 1 = iteratedDeriv j g 1) :
    iteratedDeriv k (F ∘ f) 1 = iteratedDeriv k (F ∘ g) 1 := by
  have he : f 1 = g 1 := by simpa only [iteratedDeriv_zero] using h 0 (Nat.zero_le k)
  have hG := he ▸ hF
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition hF.contDiffAt hf.contDiffAt le_rfl,
    iteratedDeriv_vcomp_eq_sum_orderedFinpartition hG.contDiffAt hg.contDiffAt le_rfl, he]
  exact Finset.sum_congr rfl fun c _ => congrArg _ (funext fun i => h _ (c.partSize_le i))

variable {y}

/-- After analytic composition the endpoint jet records the translated
arc jet, scaled in order k by the kth power of the rational scale. -/
theorem path_derivative {F : Vec d → ℂ} (hF : AnalyticAt ℂ F y) (hk : k ≤ length d N) :
    iteratedDeriv k (fun t => F (path N ρ y t)) 1 =
      (ρ : ℂ)^k * iteratedDeriv k (fun t => F (y + arc d N t)) 0 := by
  let g := fun t : ℂ => y + arc d N (ρ * (t - 1))
  let a := fun t : ℂ => (1 - t) ^ (length d N + 1)
  let v := y + arc d N (-ρ)
  have hg : AnalyticAt ℂ g 1 := analyticAt_const.add
    ((arc_analytic d N _).comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))
  have ha : AnalyticAt ℂ a 1 := (analyticAt_const.sub analyticAt_id).pow _
  have hv : AnalyticAt ℂ (fun t => a t • v) 1 := ha.smul analyticAt_const
  have h (j : ℕ) (hj : j ≤ k) : iteratedDeriv j (path N ρ y) 1 = iteratedDeriv j g 1 := by
    have hz : iteratedDeriv j a 1 = 0 := by
      rw [show a = fun t => (fun u : ℂ => u ^ (length d N + 1)) (1 - t) from rfl,
        iteratedDeriv_comp_const_sub j (fun u : ℂ => u ^ (length d N + 1)) 1]
      simp only [sub_self, iteratedDeriv_fun_pow_zero, if_neg (show j ≠ length d N + 1 by omega),
        Nat.cast_zero, smul_zero]
    change iteratedDeriv j (fun t => g t - a t • v) 1 = _
    rw [iteratedDeriv_fun_sub hg.contDiffAt hv.contDiffAt,
      iteratedDeriv_smul_const ha.contDiffAt, hz, zero_smul, sub_zero]
  have hc := jet_comp (path_analytic N ρ y 1) hg (by rwa [path_one]) h (F := F)
  let G := fun t => F (y + arc d N t)
  have hG : AnalyticAt ℂ G 0 := hF.comp_of_eq (analyticAt_const.add (arc_analytic d N 0)) (by simp)
  refine hc.trans ?_
  change iteratedDeriv k (fun t => G (ρ * (t - 1))) 1 = (ρ:ℂ)^k * iteratedDeriv k G 0
  rw [iteratedDeriv_comp_sub_const k (fun t => G (ρ * t)) 1]
  simpa only [sub_self] using scale_derivative hG ρ k

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Conjugating Taylor data along polynomial paths

At each order a single Taylor polynomial suffices on every analytic
path through the origin. Conjugation acts only on finite coefficients.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open FrameConjugate ComplexGerms.LocalBranch
noncomputable section

variable {d n : ℕ} {σ : ℂ ≃+* ℂ} {f g : Vec d → ℂ}

theorem rays_of_field (K : IntermediateField ℚ ℂ) (hσ : ∀ z ∈ K, σ z = z)
    (hf : AnalyticAt ℂ f 0)
    (h : ∀ v : Vec d, (∀ i, v i ∈ K) → ∀ k, iteratedDeriv k (fun t : ℂ => f (t • v)) 0 ∈ K)
    (v : Vec d) (k : ℕ) :
    σ (iteratedDeriv k (fun t : ℂ => f (t • v)) 0) =
      iteratedDeriv k (fun t : ℂ => f (t • (σ ∘ v))) 0 := by
  obtain ⟨q, _, hq, he⟩ := taylor_of_rays (F := fun u (_ _ : Fin 1) => f u) K 0 0 k hf
    (fun a ha => h a ha k)
  change ∀ a, iteratedDeriv k (fun t : ℂ => f (t • a)) 0 = _ at he
  have hm : MvPolynomial.map σ.toRingHom q = q :=
    MvPolynomial.ext _ _ fun a => (MvPolynomial.coeff_map _ _ _).trans (hσ _ (hq a))
  rw [he, he, map_mul, map_natCast]
  exact congrArg ((k.factorial : ℂ) * ·) ((MvPolynomial.map_eval σ.toRingHom v q).trans
    (congrArg (MvPolynomial.eval (σ ∘ v)) hm))

private theorem along {p : ℂ → Vec d} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : Deep n (fun x => f x - g x)) (hp : AnalyticAt ℂ p 0) (hz : p 0 = 0)
    {k : ℕ} (hk : k < n) :
    iteratedDeriv k (f ∘ p) 0 = iteratedDeriv k (g ∘ p) 0 := by
  have ha := (hf.fun_sub hg).comp_of_eq hp hz
  have ho := (h.comp hp hz).line ha (1 : ℂ)
  simp only [smul_eq_mul, mul_one] at ho
  have hd := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp ho k hk
  change iteratedDeriv k (fun t => (f ∘ p) t - (g ∘ p) t) 0 = 0 at hd
  rwa [iteratedDeriv_fun_sub (hf.comp_of_eq hp hz).contDiffAt (hg.comp_of_eq hp hz).contDiffAt,
    sub_eq_zero] at hd

private theorem evaluate {x y : ℂ → Vec d}
    (h : ∀ i, Related σ n (fun t => x t i) (fun t => y t i))
    (q : MvPolynomial (Fin d) ℂ) {k : ℕ} (hk : k < n) :
    σ (iteratedDeriv k (fun t => MvPolynomial.eval (x t) q) 0) =
      iteratedDeriv k (fun t => MvPolynomial.eval (y t) (q.map σ.toRingHom)) 0 := by
  have he : Related σ n (fun t => MvPolynomial.eval (x t) q)
      (fun t => MvPolynomial.eval (y t) (q.map σ.toRingHom)) := by
    induction q using MvPolynomial.induction_on with
    | C a => simpa using Related.const (σ := σ) (n := n) a
    | add a b ha hb => simpa only [map_add] using ha.add hb
    | mul_X a i ha => simpa using ha.mul (h i)
  have ht := (he.coeff hk).symm
  simp only [OrbitDescent.Jet.coeff, map_div₀, map_natCast] at ht
  exact (div_left_inj' (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mp ht

private theorem polynomial (p : Polynomial ℂ) :
    Related σ n (fun t => p.eval t) (fun t => (p.map σ.toRingHom).eval t) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simpa using ha.add hb
  | monomial k a => simpa using (Related.const (σ := σ) (n := n) a).mul (Related.id.pow k)

/-- Taylor data through order n on rays and path coordinates suffice
to conjugate the nth derivative along the path. -/
theorem analytic_path {x y : ℂ → Vec d} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ (v : Vec d) (k : ℕ), k ≤ n →
      σ (iteratedDeriv k (fun t : ℂ => f (t • v)) 0) =
        iteratedDeriv k (fun t : ℂ => g (t • (σ ∘ v))) 0)
    (hc : ∀ i, Related σ (n+1) (fun t => x t i) (fun t => y t i)) (hx : x 0 = 0) (hy : y 0 = 0) :
    σ (iteratedDeriv n (f ∘ x) 0) = iteratedDeriv n (g ∘ y) 0 := by
  obtain ⟨q, _, hq⟩ := Jets.exists_taylor hf n
  let F := fun v => MvPolynomial.eval v q
  let G := fun v => MvPolynomial.eval v (q.map σ.toRingHom)
  have hF : AnalyticAt ℂ F 0 := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
  have hG : AnalyticAt ℂ G 0 := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  have hr : (fun v => g v - G v) ∈ Jets.vanishingGerms d (n+1) := by
    apply (Jets.vanishing_iff_lines (hg.fun_sub hG)).mpr
    intro k hk w
    let v := σ.symm ∘ w
    have he : σ ∘ v = w := funext fun i => σ.apply_symm_apply (w i)
    rw [← he]
    rw [iteratedDeriv_fun_sub (line_analytic hg _).contDiffAt (line_analytic hG _).contDiffAt,
      sub_eq_zero, ← h v k (by omega)]
    have ht := along hf hF hq (p := fun t : ℂ => t • v)
      (analyticAt_id.smul analyticAt_const) (zero_smul ℂ v) hk
    refine (congrArg σ ht).trans ?_
    exact evaluate (x := fun t => t • v) (y := fun t => t • (σ ∘ v))
      (fun i => Related.id.mul (Related.const (v i))) q hk
  rw [along hf hF hq (analyticAt_pi_iff.mpr fun i => (hc i).first) hx (Nat.lt_succ_self n),
    along hg hG hr (analyticAt_pi_iff.mpr fun i => (hc i).second) hy (Nat.lt_succ_self n)]
  exact evaluate hc q (Nat.lt_succ_self n)

theorem polynomial_path (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ (v : Vec d) (k : ℕ), σ (iteratedDeriv k (fun t : ℂ => f (t • v)) 0) =
      iteratedDeriv k (fun t : ℂ => g (t • (σ ∘ v))) 0)
    (p : Fin d → Polynomial ℂ) (h₀ : ∀ i, (p i).eval 0 = 0) (n : ℕ) :
    σ (iteratedDeriv n (fun t => f (fun i => (p i).eval t)) 0) =
      iteratedDeriv n (fun t => g (fun i => ((p i).map σ.toRingHom).eval t)) 0 := by
  refine analytic_path (x := fun t i => (p i).eval t)
    (y := fun t i => ((p i).map σ.toRingHom).eval t) hf hg (fun v k _ => h v k)
    (fun i => polynomial (p i)) (funext h₀) ?_
  ext i
  change ((p i).map σ.toRingHom).eval 0 = 0
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, h₀]
  exact map_zero _

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Joining two arbitrary points of a principal open

Only the roots of the polynomial defining the complement are
deleted from the interpolating curve. Both endpoints are ordinary.
At the second endpoint use its own native marking.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} (x y : part p) (N : ℕ)

def difference : Vec d := (back p y).val - (back p x).val

def joinPoints (t : ℂ) : part p := shift x (path N 1 (difference x y) t)

private def equation : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C
    (fun i => Polynomial.C ((back p x).val i) + poly N 1 (difference x y) i) p

def deleted : Finset ℂ := (equation x y N).roots.toFinset

private theorem eval_equation (t : ℂ) :
    (equation x y N).eval t = MvPolynomial.eval ((back p x).val + path N 1 (difference x y) t) p := by
  let h : PrimeChart.Pol d →+* Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C ((back p x).val i) + poly N 1 (difference x y) i)
  have he : (Polynomial.evalRingHom t).comp h =
      MvPolynomial.eval ((back p x).val + path N 1 (difference x y) t) := by
    ext <;> simp [h]
  exact DFunLike.congr_fun he p

theorem mem_deleted (t : ℂ) :
    t ∈ deleted x y N ↔ MvPolynomial.eval ((back p x).val + path N 1 (difference x y) t) p = 0 := by
  have hn : equation x y N ≠ 0 := by
    intro h
    have he := eval_equation x y N 0
    rw [h, Polynomial.eval_zero, path_zero, add_zero] at he
    exact (back p x).property he.symm
  rw [deleted, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot, eval_equation]

@[simp] theorem zero_ordinary : 0 ∉ deleted x y N := by
  rw [mem_deleted, path_zero, add_zero]
  exact (back p x).property

@[simp] theorem one_ordinary : 1 ∉ deleted x y N := by
  rw [mem_deleted, path_one, difference, add_sub_cancel]
  exact (back p y).property

@[simp] theorem joinPoints_zero : joinPoints x y N 0 = x := by simp [joinPoints]

@[simp] theorem joinPoints_one : joinPoints x y N 1 = y := by
  have h : MvPolynomial.eval (back p y).val p ≠ 0 := (back p y).property
  simp only [joinPoints, path_one, shift, difference, add_sub_cancel, dif_pos h]
  exact into_back p y

theorem curve : PlaneVariation.Curve (model p) (deleted x y N) (joinPoints x y N) := by
  intro t ht
  refine ⟨0, .of_forall (fun _ => nonzero p _), ?_⟩
  let g := fun s => (back p x).val + path N 1 (difference x y) s
  have hg : AnalyticAt ℂ g t := analyticAt_const.add (path_analytic ..)
  have hh : AnalyticAt ℂ (fun s => (Fin.cons 1 (g s) : Vec (d+1))) t :=
    analyticAt_pi_iff.mpr fun i => Fin.cases analyticAt_const (fun j => analyticAt_pi_iff.mp hg j) i
  refine hh.congr ?_
  filter_upwards [(deleted x y N).finite_toSet.isClosed.isOpen_compl.eventually_mem ht] with s hs
  have hn := mt (mem_deleted x y N s).mpr hs
  change _ = (model p).chart 0 (joinPoints x y N s)
  rw [joinPoints, shift, dif_pos hn, chart_into]

def endPath (t : ℂ) : Vec d := path N 1 (difference x y) (1+t) - difference x y

theorem joinPoints_near_one :
    shift y ∘ endPath x y N =ᶠ[𝓝 0] fun t => joinPoints x y N (1+t) := by
  have ht : Tendsto (fun t : ℂ => 1+t) (𝓝 0) (𝓝 1) := by
    simpa using (continuous_const_add (1 : ℂ)).tendsto 0
  filter_upwards [ht.eventually ((deleted x y N).finite_toSet.isClosed.isOpen_compl.eventually_mem
    (one_ordinary x y N))] with s hs
  have he : (back p y).val + endPath x y N s = (back p x).val + path N 1 (difference x y) (1+s) := by
    unfold endPath difference
    abel
  have hn := mt (mem_deleted x y N (1+s)).mpr hs
  simp only [Function.comp_apply, joinPoints, shift, he, dif_pos hn]

variable {V : Variation (model p) r} {C : Mat r} {F : Vec d → Mat r}

theorem start_chart (h : Normalized V x C F) :
    Chart V x (joinPoints x y N) C (F ∘ path N 1 (difference x y)) := by
  have hh : Chart V x (shift x) C F := ⟨h.basis, h.analytic, h.zero, h.flags⟩
  exact hh.comp (path_analytic N 1 _ 0) (path_zero ..)

theorem end_chart (h : Normalized V y C F) :
    Chart V y (fun t => joinPoints x y N (1+t)) C (F ∘ endPath x y N) := by
  have hh : Chart V y (shift y) C F := ⟨h.basis, h.analytic, h.zero, h.flags⟩
  have ha : AnalyticAt ℂ (endPath x y N) 0 :=
    ((path_analytic N 1 _ _).comp (analyticAt_const.add analyticAt_id)).sub analyticAt_const
  exact (hh.comp ha (by simp [endPath])).congr (joinPoints_near_one x y N)


/-- The jet at the final point agrees with the standard encoding arc. -/
theorem end_jet (h : Normalized V y C F) (i j : Fin r) {k : ℕ} (hk : k ≤ length d N) :
    iteratedDeriv k (fun t => F (endPath x y N t) i j) 0 = arcJet N F i j k := by
  let w := difference x y
  let H := fun t : Vec d => F (t-w) i j
  have ha : AnalyticAt ℂ H w := (h.analytic i j).comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self w)
  change iteratedDeriv k (fun t => H (path N 1 w (1+t))) 0 = _
  rw [iteratedDeriv_comp_const_add k (fun t => H (path N 1 w t)) 1]
  simp only [add_zero, path_derivative N 1 ha hk]
  simp only [Rat.cast_one, one_pow, one_mul, H, add_sub_cancel_left, arcJet]

/-- At the starting point only formal Taylor coefficients are conjugated. -/
theorem start_jet {σ : ℂ ≃+* ℂ} {G : Vec d → Mat r} (i j : Fin r)
    (hf : AnalyticAt ℂ (fun z => F z i j) 0) (hg : AnalyticAt ℂ (fun z => G z i j) 0)
    (h : ∀ v k, σ (rayJet F v i j k) = rayJet G (σ ∘ v) i j k) (v : Vec d) (k : ℕ) :
    σ (iteratedDeriv k (fun t => F (path N 1 v t) i j) 0) =
      iteratedDeriv k (fun t => G (path N 1 (σ ∘ v) t) i j) 0 := by
  have he := polynomial_path hf hg h (poly N 1 v) (by simp) k
  simpa only [poly_map, eval_poly] using he

end
end ZilberPink.Coordinates.FlagJets.Recenter
