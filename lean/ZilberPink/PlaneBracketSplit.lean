import ZilberPink.PlaneBracketSimple
import ZilberPink.LogDegreeVariation
import ZilberPink.PlaneBundleProfile

/-! The splitting degrees control the order at infinity of each structure constant. -/

namespace ZilberPink.Coordinates.PlaneVariation

open Matrix Filter HodgeMinors LogDegree
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {hf : Curve M P f} (F : Global V hf)
    (J : Operation d)

theorem Global.simple_transformed (h : J.Flat V) (v : Vec d) (i j : Fin d) :
    ∃ r, Simple P (fun t => F.transformed J v t i j) r := by
  have he (p : ℂ) (hp : p ∈ P) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ t in 𝓝[≠] p, (t-p) * F.transformed J v t i j = g t := by
    let q : Pole P := some ⟨p,hp⟩
    let G := (V.endBasis hf q).G
    have hi : p ∈ V.logChart P f (.inr q) := Pole.center hp
    have ha := J.analytic_cleared G.D q.scale v (analyticAt_id.sub (analyticAt_const (v := p)))
      (frobenius_analytic (F.gauge_analytic hi)) (F.gauge_det hi)
    refine ⟨_,analytic_entry ha i j,?_⟩
    filter_upwards [nhdsWithin_le_nhds (q.opened.mem_nhds hi),Fuchsian.eventually_off P p,
      self_mem_nhdsWithin] with t ht ho hn
    rw [F.transformed_end J v h q ht ho,← F.gauge_inv (i := .inr q) ht]
    exact congrArg (fun A : Mat d => A i j) (J.clears G.D (Operation.Flat.puncture J h G) (sub_ne_zero.mpr hn)
      q.scale_ne (F.gauge_det (i := .inr q) ht) v)
  choose g ha he using he
  refine ⟨fun p => if hp : p ∈ P then g p hp p else 0,
    fun z hz => analytic_entry (F.analytic_transformed J v h hz) i j,fun p hp => ?_⟩
  exact ⟨_,ha p hp,by rw [dif_pos hp],he p hp⟩

theorem Operation.transform_scale (a : Fin d → ℤ) {t : ℂ} (ht : t ≠ 0)
    (C : Mat d) (i j k : Fin d) :
    J.transform ((scale a t)⁻¹ * C) (Pi.single j 1) i k =
      t^(a j + a k - a i) * J.transform C (Pi.single j 1) i k := by
  have he : (scale a t)⁻¹ = diagonal (fun u => (t^(a u))⁻¹) := by
    apply inv_eq_right_inv
    rw [scale,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    ext u
    exact mul_inv_cancel₀ (zpow_ne_zero _ ht)
  have hn : (scale a t).det ≠ 0 := by
    rw [scale,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ ht
  have hj : (scale a t).mulVec (Pi.single j 1) = t^(a j) • Pi.single j 1 := by
    ext l
    simp only [scale,mulVec_diagonal,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs with h
    · subst l; rfl
    simp
  rw [J.transform_prod,nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),hj,he,scale,
    mul_diagonal,diagonal_mul,Operation.transform,Operation.transform,mulVec_smul,map_smul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,zpow_sub₀ ht,zpow_add₀ ht]
  ring

variable (D : (V.planeAtlas hf).Splitting)

theorem Operation.leading (h : J.Flat V) (i j k : Fin d) :
    ∃ b, Leading (fun t => Global.transformed D.frame J (Pi.single j 1) t i k)
      (D.degree j + D.degree k - D.degree i - 1) b ∧ AnalyticAt ℂ b 0 := by
  let F : Global V hf := D.frame
  let q : Pole P := none
  let G := (V.endBasis hf q).G
  let v : Vec d := Pi.single j 1
  have ha := J.analytic_cleared G.D q.scale v analyticAt_id (frobenius_analytic D.regular.1) D.invertible
  refine ⟨_,?_,analytic_entry ha i k⟩
  filter_upwards [q.near_back,self_mem_nhdsWithin,D.scaled,
    ((PlaneBundle.analytic_det D.regular.1).continuousAt.eventually_ne D.invertible).filter_mono nhdsWithin_le_nhds]
    with t ht hn he hk
  change F.transformed J v t⁻¹ i k = _
  change F.gauge (.inr q) t⁻¹ = D.K t * scale D.degree t at he
  change t⁻¹ ∈ q.region ∧ t⁻¹ ∉ P at ht
  have hu := congrArg (fun A : Mat d => A i k) (J.clears G.D (Operation.Flat.puncture J h G) hn q.scale_ne hk v)
  rw [F.transformed_end J v h q ht.1 ht.2,← F.gauge_inv (i := .inr q) ht.1,he,Matrix.mul_inv_rev,
    mul_assoc,show q.param t⁻¹ = t / q.scale from q.param_back t,J.transform_scale D.degree hn _ i j k]
  change _ = _ * J.cleared G.D q.scale t (D.K t) v i k
  dsimp only at hu
  rw [← hu,Matrix.smul_apply,smul_eq_mul,← mul_assoc,zpow_sub₀ hn _ 1,zpow_one,div_mul_cancel₀ _ hn]

theorem Operation.bounded_split (h : J.Flat V) (j : Fin d) :
    ∃ B : Matrix (Fin d) (Fin d) (Polynomial ℂ),
      (∀ i k, (B i k).natDegree ≤ P.card + 1 + 3*d*(3*P.card+2)) ∧ ∀ t ∉ P,
        B.map (Polynomial.evalRingHom t) = Fuchsian.poles P t • Global.transformed D.frame J (Pi.single j 1) t := by
  choose r hr using Global.simple_transformed D.frame J h (Pi.single j 1)
  choose b hb ha using fun i k => J.leading D h i j k
  choose B he hn using fun i k => (hr i k).numerator (hb i k) (ha i k)
  refine ⟨B,fun i k => ?_,fun t ht => Matrix.ext fun i k => he i k t ht⟩
  by_cases hz : B i k = 0
  · simp [hz]
  have he := hn i k hz
  have hi := (abs_le.mp (degree_bound D i)).2
  have hj := (abs_le.mp (degree_bound D j)).1
  have hk := (abs_le.mp (degree_bound D k)).1
  have h₀ : ((B i k).natDegree:ℤ) ≤ (P.card:ℤ) + 1 + 3*d*(3*P.card+2) := by linarith
  exact_mod_cast h₀

end
end ZilberPink.Coordinates.PlaneVariation
