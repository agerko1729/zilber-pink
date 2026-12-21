import ZilberPink.BKUSymmetryEquation
import ZilberPink.BKUSymmetryPivot
import ZilberPink.BKUSymmetryReturn
import ZilberPink.BKUSymmetryGrading
import ZilberPink.EARecover
import ZilberPink.ACXClearing

/-!
# Stationary points of a flag curve

A connection preserving the filtration near one point forces the
algebraic monodromy to normalize the parabolic. With full monodromy,
this is possible only for orbit dimension zero.
-/

namespace ZilberPink.Fuchsian

open Coordinates Filter AffineLine Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}

namespace CurveSymmetry

theorem grade_generic (V : Variation (model P) r) (x : Space P) :
    grade V.weight V.label (V.H x x) ∈ lieSpace (V.rational_genericGroup (smooth P) x) := by
  have hb := (V.polarized _ _ (V.covers x)).basis
  have hg := V.rational_genericGroup (smooth P) x
  have ht := V.torus_subset_genericGroup x
  exact (hg.grade_mem_iff hb hb ht).mpr (pointGroup_le _ _ _ hg ht)

theorem domain_le_rank (V : Variation (model P) r) {z : Space P}
    (hs : V.FullMonodromyLie (smooth P) z) (x : Space P) {U : Submodule ℂ (Mat r)}
    (hm : V.algebraicMonodromy x ⊆ normalizer U) (hg : grade V.weight V.label (V.H x x) ∈ U) :
    V.data.a (whole (Space P)) ≤ Filtered.rank (parabolicSpace V.label (V.H x x)) U := by
  let B : ModelObj := ⟨Space P,2,model P,smooth P⟩
  exact (V.domain_eq_generic_rank (B := B) x).le.trans
    (filtered_rank_le_of_normalizes_grading (V.rational_genericGroup (smooth P) x)
      (V.polarized _ _ (V.covers x)).basis (grade_generic V x) ((hs.generic_le_at x).trans hm) hg)

end CurveSymmetry

namespace Realization

variable (R : Realization V A) {z : Space P}

theorem stationary_normalizes (hf : FlatForm.Adapted R (fun _ => 1)) (x : Space P)
    (ha : ∀ᶠ t in 𝓝 (coord x), A t ∈ parabolicSpace V.label 1) :
    V.algebraicMonodromy x ⊆ normalizer (parabolicSpace V.label (V.H x x)) := by
  apply matrixClosure_le_complex_normalizer
  intro e he S hS
  have ht := CurveSymmetry.parabolic_equation V.label (F := fun _ => 0) (R.analytic_conjugation x S)
    (R.analytic_connection (coord_notMem x)) analyticAt_const ((hf.parabolic_iff x S).mpr hS)
    ha (Eventually.of_forall fun _ => (parabolicSpace V.label 1).zero_mem)
    ((R.deriv_conjugation x S).mono fun t h => h.congr_deriv (add_zero _).symm)
  let f := LinearMap.toContinuousLinearMap (lowerCoordinates V.label 1)
  have hh := R.return_zero x (K := fun _ C => f (C*S*C⁻¹))
    (fun _ _ C hc hd => (f.analyticAt _).comp ((hc.mul analyticAt_const).mul (Infinitesimal.analytic_inv_family hc hd)))
    (ht.mono fun _ h => (lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mpr h) he
  apply (hf.parabolic_iff x (e.act S)).mp
  apply (lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mp
  change f (R.C x (coord x) * (e.l * S * e.v) * (R.C x (coord x))⁻¹) = 0
  simpa only [Matrix.mul_inv_rev,Matrix.inv_eq_right_inv e.lv,mul_assoc] using hh.self_of_nhds

theorem frequently_nonstationary (hf : FlatForm.Adapted R (fun _ => 1))
    (hs : V.FullMonodromyLie (smooth P) z) (hd : 0 < V.data.a (whole (Space P))) (x : Space P) :
    ∃ᶠ t in 𝓝 (coord x), A t ∉ parabolicSpace V.label 1 := by
  by_contra hn
  have he := R.stationary_normalizes hf x (by simpa only [not_frequently,not_not] using hn)
  have hh := CurveSymmetry.domain_le_rank V hs x he
    (EndHodge.parabolic_of_commute_grade (V.polarized _ _ (V.covers x)).basis _ rfl)
  rw [Filtered.rank_eq_zero_of_le le_rfl] at hh
  exact hd.not_ge hh

theorem finite_parabolic_of_pos (hA : Regular P A) (hf : FlatForm.Adapted R (fun _ => 1))
    (hs : V.FullMonodromyLie (smooth P) z) (hd : 0 < V.data.a (whole (Space P))) :
    {t : ℂ | t ∉ P ∧ A t ∈ parabolicSpace V.label 1}.Finite := by
  obtain ⟨t,ht,ht'⟩ := ((R.frequently_nonstationary hf hs hd z).and_eventually
    (P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem z))).exists
  let f := lowerCoordinates V.label 1
  have hem (X : Mat r) (ij : lowerEntries V.label) : f X ij = X ij.val.1 ij.val.2 := by
    change ((1:Mat r)⁻¹ * X * 1) _ _ = _
    rw [inv_one,one_mul,mul_one]
  have hz : f (A t) ≠ 0 := fun h => ht ((lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mp h)
  obtain ⟨ij,hij⟩ := Function.ne_iff.mp hz
  rw [hem] at hij
  obtain ⟨N,q,hq⟩ := hA
  have hn : q ij.val.1 ij.val.2 ≠ 0 := by
    intro he
    apply hij
    rw [hq _ ht',he,Polynomial.eval_zero,zero_div]
    rfl
  apply (Polynomial.finite_setOf_isRoot hn).subset
  rintro u ⟨hu,hu'⟩
  have he : f (A u) ij = 0 := congrFun ((lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mpr hu') ij
  rw [hem,hq u hu,div_eq_iff (pow_ne_zero _ ((poles_ne_zero P u).mpr hu)),zero_mul] at he
  exact he

theorem finite_parabolic (hA : Regular P A) (hf : FlatForm.Adapted R (fun _ => 1))
    (hs : V.FullMonodromyLie (smooth P) z) (hd : 2 ≤ V.data.a (whole (Space P))) :
    {t : ℂ | t ∉ P ∧ A t ∈ parabolicSpace V.label 1}.Finite :=
  R.finite_parabolic_of_pos hA hf hs (by omega)

end Realization
end
end ZilberPink.Fuchsian
