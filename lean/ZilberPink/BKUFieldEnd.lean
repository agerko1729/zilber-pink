import ZilberPink.ArithmeticPatch
import ZilberPink.EADerivative
import ZilberPink.ENVariation

/-!
# The arithmetic comparison on endomorphisms

Both frames act by conjugation on endomorphisms. The induced
connection acts by commutators and has regular coefficients in
the same base coordinates.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d n : ℕ} {w : Vec d → Vec n} {c S : Vec d → Mat r}

namespace EndHodge

theorem regular_action (hc : ∀ i j, RegularOverAlgebraics w (fun t => c t i j))
    (hw : ContinuousAt w 0) (h₀ : (c 0).det ≠ 0) (u v : Fin (r*r)) :
    RegularOverAlgebraics w (fun t => action (c t) u v) := by
  obtain ⟨i,j,rfl⟩ := exists_index u
  obtain ⟨k,l,rfl⟩ := exists_index v
  simp only [action_index]
  exact (hc i k).mul (RegularOverAlgebraics.matrix_inv hc hw h₀ l j)

theorem regular_ad (hc : ∀ i j, RegularOverAlgebraics w (fun t => c t i j))
    (u v : Fin (r*r)) : RegularOverAlgebraics w (fun t => ad (c t) u v) := by
  have h (i j : Fin r) : RegularOverAlgebraics w (fun _ => (1 : Mat r) i j) := by
    by_cases he : i = j
    · subst j; simpa using RegularOverAlgebraics.polynomial (z := w) 1
    · simpa [he] using RegularOverAlgebraics.polynomial (z := w) 0
  have hm : RegularOverAlgebraics w (fun _ => (-1 : ℂ)) := by
    simpa using RegularOverAlgebraics.polynomial (z := w) (-1)
  obtain ⟨i,j,rfl⟩ := exists_index u
  obtain ⟨k,l,rfl⟩ := exists_index v
  simp only [ad, Matrix.sub_apply, pair_index, sub_eq_add_neg]
  simpa only [neg_one_mul] using ((hc i k).mul (h l j)).add (hm.mul ((h i k).mul (hc l j)))

private theorem push_ad {A : Mat r} (ha : A.det ≠ 0) (T : Mat r) :
    action A * ad (A⁻¹*T) = ad (T*A⁻¹) * action A := by
  have hu := isUnit_iff_ne_zero.mpr ha
  simp only [action, ad, mul_sub, sub_mul, pair_mul, mul_one, one_mul]
  rw [← mul_assoc A A⁻¹, A.mul_nonsing_inv hu, one_mul,
    mul_assoc T A⁻¹, A.nonsing_inv_mul hu, mul_one, mul_assoc]

theorem derivativeAt_action {x : Vec d} (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) x)
    (hx : (c x).det ≠ 0) (v : Vec d) :
    derivativeAt (fun t => action (c t)) x v =
      ad (derivativeAt c x v * (c x)⁻¹) * action (c x) := by
  have h : AnalyticAt ℂ (fun t : Vec d => x + t) 0 := analyticAt_const.add analyticAt_id
  have ht := tangent_action_frame (B := fun t => c (x + t))
    (fun i j => (hc i j).comp_of_eq h (add_zero x)) (by simpa using hx) v
  change (action (c (x + 0)))⁻¹ * derivativeAt (fun t => action (c (x + t))) 0 v =
    ad ((c (x + 0))⁻¹ * derivativeAt (fun t => c (x + t)) 0 v) at ht
  rw [derivativeAt_shift (fun t => action (c t)), derivativeAt_shift c, add_zero] at ht
  rw [← push_ad hx, ← ht, ← mul_assoc,
    (action (c x)).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (action_det_ne hx)), one_mul]

open scoped Matrix.Norms.Elementwise in
private theorem ad_sum (b : Vec n) (A : Fin n → Mat r) :
    ad (-(∑ i, b i • A i)) = -(∑ i, b i • ad (A i)) := by
  simp only [← fderiv_action_apply, map_neg, map_sum, map_smul]

end EndHodge

noncomputable def BaseDeRham.endomorphisms (D : BaseDeRham w c S)
    (hw : ContinuousAt w 0) (hc : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0)
    (h₀ : (c 0).det ≠ 0) (hS : (S 0).det ≠ 0) :
    BaseDeRham w (fun t => EndHodge.action (c t)) (fun t => EndHodge.action (S t)) where
  Γ t k := EndHodge.ad (D.Γ t k)
  connectionRegular k := EndHodge.regular_ad (D.connectionRegular k)
  flagRegular i j := by
    have hd : (c 0 * S 0).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero h₀ hS
    simpa only [EndHodge.action_mul] using
      EndHodge.regular_action (c := fun t => c t * S t) D.flagRegular hw hd i j
  horizontal := by
    have ha : ∀ᶠ t in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun u => c u i j) t :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => (hc i j).eventually_analyticAt
    filter_upwards [D.horizontal, ha, (analytic_det_frame hc).continuousAt.eventually_ne h₀]
      with t hh ht hd v
    rw [EndHodge.derivativeAt_action ht hd, hh v, neg_mul, mul_assoc,
      (c t).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), mul_one, EndHodge.ad_sum, neg_mul]

namespace Variation.ArithmeticPatch

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

/-- Induce the arithmetic patch on the full lattice of endomorphisms. -/
noncomputable def endomorphisms : V.endomorphisms.ArithmeticPatch L where
  i := D.i
  mem := D.mem
  S t := EndHodge.action (D.S t)
  frame := by
    have h : L.g 0 ∈ V.patch D.i := by rw [L.center]; exact D.mem
    exact EndHodge.horizontalFrame D.frame
      ((L.plot.eventually_of_near (V.openPatch _ _ h)).mono fun t ht => (V.polarized _ _ ht).basis)
  c t := EndHodge.action (D.c t)
  analytic := EndHodge.analytic_action_frame D.analytic D.invertible
  invertible := EndHodge.action_det_ne D.invertible
  deRham := D.deRham.endomorphisms (L.plot.analytic_chart L.chart.self_of_nhds).continuousAt
    D.analytic D.invertible D.frame.flags.self_of_nhds.1

@[simp] theorem endomorphisms_i : D.endomorphisms.i = D.i := rfl

@[simp] theorem endomorphisms_c (t : Vec d) :
    D.endomorphisms.c t = EndHodge.action (D.c t) := rfl

@[simp] theorem endomorphisms_S (t : Vec d) :
    D.endomorphisms.S t = EndHodge.action (D.S t) := rfl

@[simp] theorem endomorphisms_Γ (t : Vec d) (k : Fin n) :
    D.endomorphisms.deRham.Γ t k = EndHodge.ad (D.deRham.Γ t k) := rfl

end Variation.ArithmeticPatch
end ZilberPink.Coordinates
