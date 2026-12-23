import ZilberPink.FrameConjugateInverse
import ZilberPink.Recenter.Projective

/-!
# Comparison of highest-column jets in an arithmetic patch
-/

/-!
## Taylor comparison in a horizontal matrix system

Conjugate the finite jets of the coefficients and the initial
matrix. The differential equation gives the comparison for the
solution by induction on the order.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
namespace Adjacent
open Matrix Filter FrameConjugate
open scoped Topology
noncomputable section

variable {σ : ArithmeticAut} {n r : ℕ} {f g : ℂ → ℂ}

def Linked (σ : ArithmeticAut) (f g : ℂ → ℂ) := ∀ n, Related σ.toRingEquiv n f g

private theorem deriv_of_related (h : Related σ.toRingEquiv n f g) {k : ℕ} (hk : k < n) :
    σ (iteratedDeriv k f 0) = iteratedDeriv k g 0 := by
  have ht := (h.coeff hk).symm
  simp only [OrbitDescent.Jet.coeff, map_div₀, map_natCast] at ht
  exact (div_left_inj' (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mp ht

theorem Linked.jet (h : Linked σ f g) (k : ℕ) : σ (iteratedDeriv k f 0) = iteratedDeriv k g 0 :=
  deriv_of_related (h (k+1)) (Nat.lt_succ_self _)

private theorem related_of_deriv (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (he : ∀ k < n, σ (iteratedDeriv k f 0) = iteratedDeriv k g 0) : Related σ.toRingEquiv n f g := by
  refine ⟨hf, hg, fun k hk => ?_⟩
  simp only [FrameTaylor.scaled, OrbitDescent.Jet.coeff, one_pow, one_mul, map_div₀, map_natCast]
  exact congrArg (· / (k.factorial : ℂ)) (he k hk).symm

theorem Linked.derivative (h : Linked σ f g) : Linked σ (deriv f) (deriv g) := by
  intro n
  apply related_of_deriv (h 0).first.deriv (h 0).second.deriv
  intro k _
  rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
  exact h.jet (k+1)

theorem Linked.congr {u v : ℂ → ℂ} (h : Linked σ f g) (hu : f =ᶠ[𝓝 0] u) (hv : g =ᶠ[𝓝 0] v) :
    Linked σ u v := fun n => (h n).congr hu hv

theorem Linked.div {u v : ℂ → ℂ} (h : Linked σ f g) (k : Linked σ u v) (hu : u 0 ≠ 0) :
    Linked σ (fun t => f t / u t) (fun t => g t / v t) := by
  intro n
  simpa only [div_eq_mul_inv] using (h n).mul (FrameConjugate.inverse k hu n)

theorem linked_eval {I : Type} {u v : ℂ → I → ℂ} (h : ∀ i, Linked σ (fun t => u t i) (fun t => v t i))
    (p : MvPolynomial I (algebraicClosure ℚ ℂ)) :
    Linked σ (fun t => MvPolynomial.eval₂ (algebraMap _ ℂ) (u t) p)
      (fun t => MvPolynomial.eval₂ (algebraMap _ ℂ) (v t) p) := by
  intro n
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he := Related.const (σ := σ.toRingEquiv) (n := n) (c : ℂ)
    change Related _ _ _ (fun _ => σ (c : ℂ)) at he
    rw [σ.fix (mem_algebraicClosure_iff.mp c.property)] at he
    simpa only [MvPolynomial.eval₂_C] using he
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.mul (h i n)

theorem related_sum {u v : Fin r → ℂ → ℂ}
    (h : ∀ i, Related σ.toRingEquiv n (u i) (v i)) (s : Finset (Fin r)) :
    Related σ.toRingEquiv n (fun t => ∑ i ∈ s, u i t) (fun t => ∑ i ∈ s, v i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using Related.const (σ := σ.toRingEquiv) (n := n) 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

variable {A B F G : ℂ → Mat r}

def Link (σ : ArithmeticAut) (A B : ℂ → Mat r) :=
  ∀ i j, Linked σ (fun t => A t i j) (fun t => B t i j)

theorem Link.mul (h : Link σ A B) (k : Link σ F G) :
    Link σ (fun t => A t * F t) (fun t => B t * G t) :=
  fun i j n => related_sum (fun l => (h i l n).mul (k l j n)) Finset.univ

theorem Link.inv (h : Link σ A B) (hd : (A 0).det ≠ 0) :
    Link σ (fun t => (A t)⁻¹) (fun t => (B t)⁻¹) := by
  let K := algebraicClosure ℚ ℂ
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) K
  let e := fun (T : Mat r) => MvPolynomial.eval₂Hom (algebraMap K ℂ) (fun i : Fin r × Fin r => T i.1 i.2)
  have he T : (e T).mapMatrix X = T := Matrix.mvPolynomialX_map_eval₂ _ _
  have hdet T : e T X.det = T.det := by rw [RingHom.map_det, he]
  have hadj T i j : e T (X.adjugate i j) = T.adjugate i j :=
    congrArg (fun U : Mat r => U i j) (((e T).map_adjugate X).trans (congrArg Matrix.adjugate (he T)))
  have ht p : Linked σ (fun t => e (A t) p) (fun t => e (B t) p) :=
    linked_eval (fun ij : Fin r × Fin r => h ij.1 ij.2) p
  have H : Linked σ (fun t => (A t).det) (fun t => (B t).det) := by simpa only [hdet] using ht X.det
  intro i j n
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, hadj]
    using (FrameConjugate.inverse H hd n).mul (ht (X.adjugate i j) n)

def Solves (A F : ℂ → Mat r) :=
  ∀ i j, deriv (fun t => F t i j) =ᶠ[𝓝 0] fun t => (A t * F t) i j

theorem Link.solution (h : Link σ A B)
    (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hg : ∀ i j, AnalyticAt ℂ (fun t => G t i j) 0)
    (hf' : Solves A F) (hg' : Solves B G) (h₀ : (F 0).map σ = G 0) : Link σ F G := by
  have he (n : ℕ) : ∀ i j, Related σ.toRingEquiv n (fun t => F t i j) (fun t => G t i j) := by
    induction n with
    | zero => exact fun i j => ⟨hf i j, hg i j, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      intro i j
      refine related_of_deriv (hf i j) (hg i j) fun k hk => ?_
      cases k with
      | zero => simpa using congrArg (fun T : Mat r => T i j) h₀
      | succ k =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ', (hf' i j).iteratedDeriv_eq, (hg' i j).iteratedDeriv_eq]
        exact deriv_of_related (related_sum (fun l => (h i l n).mul (ih l j)) Finset.univ) (by omega)
  exact fun i j n => he n i j

end
end Adjacent
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Comparing two paths on the same arithmetic patch

The neighborhood is fixed by the equations for the connection and
the filtration, independently of the paths and the automorphism.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
namespace Adjacent
open Matrix Filter FrameConjugate
open scoped Topology
noncomputable section
variable {m n r : ℕ} {w : Vec m → Vec n} {f : Vec m → ℂ}
    {σ : ArithmeticAut} {u v : ℂ → Vec m}

private theorem regular_link (hf : RegularOverAlgebraics w f) :
    ∀ᶠ t in 𝓝 0, ∀ (σ : ArithmeticAut) (u v : ℂ → Vec m), Tendsto u (𝓝 0) (𝓝 0) → Tendsto v (𝓝 0) (𝓝 t) →
      (∀ i, Linked σ (fun z => w (u z) i) (fun z => w (v z) i)) → Linked σ (f ∘ u) (f ∘ v) := by
  obtain ⟨p, q, h⟩ := hf
  filter_upwards [h.eventually_nhds] with t ht σ u v hu hv hw
  have ha := hu.eventually h
  have hb := hv.eventually ht
  exact ((linked_eval hw p).div (linked_eval hw q) ha.self_of_nhds.1).congr
    (ha.mono fun _ h => h.2.symm) (hb.mono fun _ h => h.2.symm)

variable {c S : Vec m → Mat r} (D : BaseDeRham w c S)

private def connection (u : ℂ → Vec m) (z : ℂ) : Mat r :=
  -(∑ l, deriv (fun t => w (u t) l) z • D.Γ (u z) l)

private def solution (c : Vec m → Mat r) (u : ℂ → Vec m) (z : ℂ) : Mat r :=
  c (u z) * (c (u 0))⁻¹

private theorem path_solution (hu : AnalyticAt ℂ u 0) (hw : AnalyticAt ℂ w (u 0))
    (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) (u 0))
    (hh : ∀ᶠ t in 𝓝 (u 0), ∀ v, derivativeAt c t v = -((∑ i, fderiv ℂ w t v i • D.Γ t i) * c t)) :
    (∀ i j, AnalyticAt ℂ (fun z => solution c u z i j) 0) ∧ Solves (connection D u) (solution c u) := by
  let B := (c (u 0))⁻¹
  have ha i j : AnalyticAt ℂ (fun z => solution c u z i j) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun l _ => ((hc i l).comp hu).mul (analyticAt_const (v := B l j))
  have hd := eventually_all.mpr fun i => eventually_all.mpr fun j => (hc i j).eventually_analyticAt
  have ht := hu.continuousAt.tendsto
  refine ⟨ha, fun i j => ?_⟩
  filter_upwards [hu.eventually_analyticAt, ht.eventually hw.eventually_analyticAt, ht.eventually hd, ht.eventually hh]
    with z hu hw hc hh
  have h (l) : HasDerivAt (fun t => c (u t) i l * B l j)
      (derivativeAt c (u z) (deriv u z) i l * B l j) z :=
    ((hc i l).differentiableAt.hasFDerivAt.comp_hasDerivAt z hu.differentiableAt.hasDerivAt).mul_const _
  have he : deriv (fun t => solution c u t i j) z = (derivativeAt c (u z) (deriv u z) * B) i j :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => h l).deriv
  have hk l : deriv (fun t => w (u t) l) z = fderiv ℂ w (u z) (deriv u z) l := by
    exact ((analyticAt_pi_iff.mp hw l).differentiableAt.hasFDerivAt.comp_hasDerivAt z
      hu.differentiableAt.hasDerivAt).deriv.trans (DFunLike.congr_fun (fderiv_apply hw.differentiableAt l) _)
  rw [he, hh]
  simp only [connection, hk, solution, neg_mul, mul_assoc, B]

private theorem solution_frame (hc : ∀ᶠ z in 𝓝 0, (c (u z)).det ≠ 0) :
    (fun z => (solution c u z)⁻¹ * (c (u z) * S (u z))) =ᶠ[𝓝 0] fun z => c (u 0) * S (u z) := by
  have hd := hc.self_of_nhds
  filter_upwards [hc] with z hz
  simp only [solution, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hz)]

include D in
/-- The same arithmetic germs work on every sufficiently nearby
pair of paths whose base coordinates have conjugate jets. -/
theorem eventual_link (hw : AnalyticAt ℂ w 0) (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0)
    (hd : (c 0).det ≠ 0) :
    ∀ᶠ t in 𝓝 0, ∀ (σ : ArithmeticAut) (u v : ℂ → Vec m), AnalyticAt ℂ u 0 → AnalyticAt ℂ v 0 →
      u 0 = 0 → v 0 = t →
      (∀ i, Linked σ (fun z => w (u z) i) (fun z => w (v z) i)) →
      Link σ (fun z => c 0 * S (u z)) (fun z => c t * S (v z)) := by
  have hS := eventually_all.mpr fun i => eventually_all.mpr fun j => regular_link (D.flagRegular i j)
  have hΓ := eventually_all.mpr fun k => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => regular_link (D.connectionRegular k i j)
  have hca := eventually_all.mpr fun i => eventually_all.mpr fun j => (hc i j).eventually_analyticAt
  have hcn := (analytic_det_frame hc).continuousAt.eventually_ne hd
  filter_upwards [hS, hΓ, hw.eventually_analyticAt, hca, hcn.eventually_nhds, D.horizontal.eventually_nhds]
    with t hS hΓ hw' hc' hd' hh σ u v hu hv hu₀ hv₀ he
  have ht := hu₀ ▸ hu.continuousAt.tendsto
  have ht' := hv₀ ▸ hv.continuousAt.tendsto
  have hf : Link σ (fun z => c (u z) * S (u z)) (fun z => c (v z) * S (v z)) :=
    fun i j => hS i j σ u v ht ht' he
  have hA : Link σ (connection D u) (connection D v) := by
    intro i j n
    have h := related_sum (fun l => ((he l).derivative n).mul (hΓ l i j σ u v ht ht' he n)) Finset.univ
    simpa only [connection, Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Function.comp_apply, map_zero, zero_sub] using (Related.const (σ := σ.toRingEquiv) 0).sub h
  obtain ⟨hu', hu''⟩ := path_solution D hu (by rwa [hu₀]) (by rwa [hu₀]) (by rw [hu₀]; exact D.horizontal)
  obtain ⟨hv', hv''⟩ := path_solution D hv (by rwa [hv₀]) (by rwa [hv₀]) (by rwa [hv₀])
  have hU : solution c u 0 = 1 := by simp only [solution, hu₀, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
  have hV : solution c v 0 = 1 := by simp only [solution, hv₀, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd'.self_of_nhds)]
  have h := hA.solution hu' hv' hu'' hv'' (by rw [hU, hV]; exact map_one σ.toRingHom.mapMatrix)
  have h₁ := solution_frame (S := S) (ht.eventually hcn)
  have h₂ := solution_frame (S := S) (ht'.eventually hd')
  rw [hu₀] at h₁
  rw [hv₀] at h₂
  intro i j
  exact (((h.inv (by simp [hU])).mul hf) i j).congr
    (h₁.mono fun _ he => congrArg (fun T : Mat r => T i j) he)
    (h₂.mono fun _ he => congrArg (fun T : Mat r => T i j) he)

end
end Adjacent
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Marked column germs at nearby conjugate centers

Both columns are read in the same flat marking. The neighborhood
is chosen before the conjugating automorphism or the arc order.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Matrix Filter AffinePrincipal Adjacent
open scoped Topology
noncomputable section

variable {d m r : ℕ} {p : PrimeChart.Pol d}

/-- A holomorphic vector lift in the highest Hodge piece. -/
structure ColumnGerm (V : Variation (model p) r) (x y : part p) (N : ℕ)
    (i : Fin r) (u : ℂ → Vec r) : Prop where
  analytic : AnalyticAt ℂ u 0
  mem : ∀ᶠ s in 𝓝 0, u s ≠ 0 ∧ u s ∈ piece V.label (V.H x (shift y (arc d N s))) (V.label i)

private theorem chart_link {x y : part p} {j : Fin (d+1)} (hj : (model p).rep x j ≠ 0)
    (σ : ArithmeticAut) (he : (back p y).val = σ ∘ (back p x).val) (N : ℕ) (i : Fin (d+1)) :
    Linked σ (fun s => (model p).chart j (shift x (arc d N s)) i)
      (fun s => (model p).chart j (shift y (arc d N s)) i) := by
  let z := fun v s => (model p).chart 0 (shift v (arc d N s))
  have h (l : Fin (d+1)) : Linked σ (fun s => z x s l) (fun s => z y s l) := by
    refine Fin.cases ?_ (fun k => ?_) l
    · have hz v s : z v s 0 = 1 := div_self (nonzero p _)
      intro n
      simpa only [hz, map_one] using FrameConjugate.Related.const (σ := σ.toRingEquiv) (n := n) 1
    have hk v : (fun s => (back p v).val k + (arc d N s) k) =ᶠ[𝓝 0] fun s => z v s k.succ :=
      ((arc_tendsto d N).eventually (back_shift v)).mono fun _ ht => (congrFun ht k).symm
    refine Linked.congr ?_ (hk x) (hk y)
    intro n
    rw [he]
    exact (FrameConjugate.Related.const _).add (FrameConjugate.Related.id.pow (exponent d N k))
  have h₀ : z x 0 j ≠ 0 := by
    simp only [z, arc_zero, shift_zero]
    exact div_ne_zero hj (nonzero p _)
  have hz v : (fun s => z v s i / z v s j) =ᶠ[𝓝 0] fun s => (model p).chart j (shift v (arc d N s)) i :=
    .of_forall fun _ => div_div_div_cancel_right₀ (nonzero p _) _ _
  exact ((h i).div (h j) h₀).congr (hz x) (hz y)

variable (hp : p ≠ 0) {x : (obj p hp).X} (L : (obj p hp).M.ImmersedPlot (whole (obj p hp).X) x m)
local notation "M" => ModelObj.M (obj p hp)

private structure Position (y : (obj p hp).X) (t : Vec m) : Prop where
  chart : (M).rep y L.j ≠ 0
  analytic : AnalyticAt ℂ L.q ((M).chart L.j y)
  value : L.q ((M).chart L.j y) = t
  recovers : (M).Near y (fun a => L.g (L.q ((M).chart L.j a)) = a)

private theorem positions : ∀ᶠ t in 𝓝 0, Position hp L (L.g t) t := by
  let w := (M).chart L.j ∘ L.g
  have hw : AnalyticAt ℂ w 0 := L.plot.analytic_chart L.chart.self_of_nhds
  have ht : Tendsto w (𝓝 0) (𝓝 ((M).chart L.j x)) := by
    simpa only [w, Function.comp_apply, L.center] using hw.continuousAt.tendsto
  have hq : Tendsto (L.q ∘ w) (𝓝 0) (𝓝 0) := by
    simpa only [L.origin] using L.analytic.continuousAt.tendsto.comp ht
  let T := fderiv ℂ w 0
  let A := LinearMap.toContinuousLinearMap T.toLinearMap.leftInverse
  let e := ContinuousLinearEquiv.refl ℂ (Vec m)
  have he : A.comp T = e.toContinuousLinearMap := ContinuousLinearMap.ext fun v =>
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr L.immersed) v
  have hd : HasStrictFDerivAt (A ∘ w) e.toContinuousLinearMap 0 := by
    rw [← he]
    exact A.hasStrictFDerivAt.comp 0 hw.hasStrictFDerivAt
  let a := hd.localInverse (A ∘ w) e 0
  have h₁ : ∀ᶠ t in 𝓝 0, a (A (w t)) = t := hd.eventually_left_inverse
  have hr := L.recovers.mono fun v h => (h (Set.mem_univ v)).2
  have h₂ := L.plot.eventually_of_near (P := fun y => (M).Near y (fun v => L.g (L.q ((M).chart L.j v)) = v))
    (by rw [L.center]; exact hr.near)
  filter_upwards [L.chart, ht.eventually L.analytic.eventually_analyticAt, h₁, hq.eventually h₁, h₂] with t hj ha hb hc hr
  refine ⟨hj, ha, ?_, hr⟩
  have hv : w (L.q (w t)) = w t := congrArg ((M).chart L.j) hr.self
  change a (A (w (L.q (w t)))) = L.q (w t) at hc
  rw [hv, hb] at hc
  exact hc.symm

private def alongPlot (N : ℕ) (y : (obj p hp).X) (s : ℂ) :=
  L.q ((M).chart L.j (shift y (arc d N s)))

private theorem along_properties {y : (obj p hp).X} {t : Vec m} (h : Position hp L y t) (N : ℕ) :
    AnalyticAt ℂ (alongPlot hp L N y) 0 ∧ alongPlot hp L N y 0 = t ∧
      ∀ᶠ s in 𝓝 0, L.g (alongPlot hp L N y s) = shift y (arc d N s) := by
  have ha := (plot_shift y).analytic_chart (j := L.j) (by rw [shift_zero]; exact h.chart)
  refine ⟨(h.analytic.comp_of_eq ha (congrArg ((M).chart L.j) (shift_zero y))).comp_of_eq (arc_analytic d N 0) (arc_zero d N),
    by simp only [alongPlot, arc_zero, shift_zero, h.value], ?_⟩
  exact (arc_tendsto d N).eventually ((near_iff_shift y _).mp h.recovers)

variable {L} {V : Variation (obj p hp).M r} (D : V.ArithmeticPatch L)

def arcColumn (N : ℕ) (i : Fin r) (y : (obj p hp).X) (s : ℂ) : Vec r :=
  (D.S (alongPlot hp L N y s)).col i

private theorem columns (h : D.i = x) (i : Fin r) (hmax : ∀ j, V.label j ≤ V.label i) :
    ∀ᶠ t in 𝓝 0, ∀ N, ColumnGerm V x (L.g t) N i (arcColumn hp D N i (L.g t)) := by
  have ha := eventually_all.mpr fun j => (D.frame.analytic j i).eventually_analyticAt
  filter_upwards [positions hp L, ha, D.frame.flags.eventually_nhds] with t ht ha hf N
  obtain ⟨hu, hu₀, he⟩ := along_properties hp L ht N
  refine ⟨analyticAt_pi_iff.mpr (fun j => (ha j).comp_of_eq hu hu₀), ?_⟩
  filter_upwards [(hu₀ ▸ hu.continuousAt.tendsto).eventually hf, he] with s hs hq
  refine ⟨fun e => hs.1 (det_eq_zero_of_column_eq_zero i fun k => congrFun e k), ?_⟩
  have hv := (hs.2 _).subset (column_mem_step V.label _ i)
  rw [Function.comp_apply, hq, h] at hv
  obtain ⟨v, hv, he⟩ := hv
  exact ⟨v, fun j hj => hv j (fun hj' => hj (le_antisymm (hmax j) hj')), he⟩

theorem jet_mulVec (A : Mat r) {u : ℂ → Vec r} (hu : AnalyticAt ℂ u 0) (k : ℕ) (i : Fin r) :
    iteratedDeriv k (fun s => A.mulVec (u s) i) 0 =
      A.mulVec (fun j => iteratedDeriv k (fun s => u s j) 0) i := by
  have h j : AnalyticAt ℂ (fun s => A i j * u s j) 0 := analyticAt_const.mul (analyticAt_pi_iff.mp hu j)
  change iteratedDeriv k (fun s => ∑ j, A i j * u s j) 0 = _
  rw [iteratedDeriv_fun_sum (fun j _ => (h j).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field, Matrix.mulVec, dotProduct]

private theorem column_jets {A B : Mat r} {u v : ℂ → Vec r} (σ : ArithmeticAut)
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) (hd : B.det ≠ 0)
    (h : ∀ i, Linked σ (fun s => A.mulVec (u s) i) (fun s => B.mulVec (v s) i)) (k : ℕ) :
    (B⁻¹ * A.map σ).mulVec (σ ∘ fun j => iteratedDeriv k (fun s => u s j) 0) =
      fun j => iteratedDeriv k (fun s => v s j) 0 := by
  let U := fun j => iteratedDeriv k (fun s => u s j) 0
  let W := fun j => iteratedDeriv k (fun s => v s j) 0
  have he : (A.map σ).mulVec (σ ∘ U) = B.mulVec W := by
    funext i
    have hk := (h i).jet k
    rw [jet_mulVec A hu, jet_mulVec B hv] at hk
    exact (σ.toRingHom.map_mulVec A U i).symm.trans hk
  change (B⁻¹ * A.map σ).mulVec (σ ∘ U) = W
  rw [← mulVec_mulVec, he, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mulVec]

/-- Compare every order of the two vector lifts, including their
values. The field automorphism acts on coefficients only. -/
theorem adjacent_columns (h : D.i = x) (i : Fin r) (hmax : ∀ j, V.label j ≤ V.label i) :
    ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, (back p (L.g t)).val = σ ∘ (back p x).val → ∀ N,
      let u := arcColumn hp D N i x
      let u' := arcColumn hp D N i (L.g t)
      let E := (D.c t)⁻¹ * (D.c 0).map σ
      ColumnGerm V x x N i u ∧ ColumnGerm V x (L.g t) N i u' ∧
        ∀ k, E.mulVec (σ ∘ fun j => iteratedDeriv k (fun s => u s j) 0) =
          fun j => iteratedDeriv k (fun s => u' s j) 0 := by
  have hc := columns hp D h i hmax
  have hx := hc.self_of_nhds
  have ho := (positions hp L).self_of_nhds
  rw [L.center] at hx ho
  have hD := eventual_link D.deRham (L.plot.analytic_chart L.chart.self_of_nhds) D.analytic D.invertible
  filter_upwards [hc, positions hp L, hD, (analytic_det_frame D.analytic).continuousAt.eventually_ne D.invertible]
    with t hc ht hD hd σ he N
  obtain ⟨hu, hu₀, hux⟩ := along_properties hp L ho N
  obtain ⟨hv, hv₀, hvy⟩ := along_properties hp L ht N
  have hm := hD σ _ _ hu hv hu₀ hv₀ fun j =>
    (chart_link ho.chart σ he N j).congr
      (hux.mono fun _ ht => congrArg (fun a => (M).chart L.j a j) ht.symm)
      (hvy.mono fun _ ht => congrArg (fun a => (M).chart L.j a j) ht.symm)
  exact ⟨hx N, hc N, column_jets σ (hx N).analytic (hc N).analytic hd (fun j => hm j i)⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter
