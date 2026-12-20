import ZilberPink.PlaneComparisonRegular
import ZilberPink.PlaneComparisonValues
import ZilberPink.PlaneConjugateScale
import ZilberPink.PlaneBundleProfile

/-!
# Normalized logarithmic systems in a splitting frame

On the arithmetic punctured line the degree profile and the
normalized spectra persist under coefficient conjugation.
-/

namespace ZilberPink.Coordinates.LogDegree

open Matrix Filter HodgeMinors PlaneVariation Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {a : Fin r → ℤ}

structure NormalSplit (P : Finset ℂ) (A : ℂ → Mat r) (a : Fin r → ℤ) : Prop where
  fitted : Fitted P A a
  finite : ∀ p ∈ P, NormalAt A p
  endValue : ∃ B : ℂ → Mat r, AnalyticAt ℂ B 0 ∧ UnitSpectrum (indices a - B 0) ∧
    ∀ i j, Leading (fun t => A t i j) (1+a j-a i) (fun t => B t i j)

theorem NormalSplit.conjugate (h : NormalSplit P A a) (hp : ∀ z ∈ P, IsAlgebraic ℚ z)
    (σ : ArithmeticAut) : NormalSplit P (Fuchsian.conjugate σ A) a := by
  refine ⟨h.fitted.conjugate hp σ,?_,?_⟩
  · intro p ht
    obtain ⟨B,hb,hu,he⟩ := h.finite p ht
    choose c hc hv hg using fun i j => (h.fitted i j).conjugate_finite hp σ ht (analytic_entry hb i j)
      (he.mono fun _ hk => congrArg (fun T : Mat r => T i j) hk)
    let C : ℂ → Mat r := fun t i j => c i j t
    refine ⟨C,analytic_entries hc,?_,?_⟩
    · rw [show C p = (B p).map σ from Matrix.ext hv]
      exact hu.map σ
    exact (eventually_all.mpr fun i => eventually_all.mpr (hg i)).mono fun _ ht => Matrix.ext ht
  obtain ⟨B,hb,hu,he⟩ := h.endValue
  choose c hc hv hg using fun i j => (h.fitted i j).conjugate_leading hp σ (analytic_entry hb i j) (he i j)
  let C : ℂ → Mat r := fun t i j => c i j t
  refine ⟨C,analytic_entries hc,?_,hg⟩
  have hi : indices a - C 0 = (indices a - B 0).map σ := by
    ext i j
    change indices a i j - c i j 0 = σ (indices a i j - B 0 i j)
    rw [hv,map_sub]
    simp only [indices,diagonal_apply]
    split_ifs <;> simp
  rw [hi]
  exact hu.map σ

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} {V : Variation M r} {hf : Curve M P f}

theorem normalSplit_of_splitting (D : (V.planeAtlas hf).Splitting) :
    NormalSplit P (Global.connection D.frame) D.degree := by
  let F : Global V hf := D.frame
  refine ⟨(F.presentation D.regular D.invertible).some.fitted,?_,?_⟩
  · intro p hp
    let q : Pole P := some ⟨p,hp⟩
    have hi : p ∈ V.logChart P f (.inr q) := Pole.center hp
    have ht := frobenius_analytic (F.gauge_analytic hi)
    have hn := F.gauge_det hi
    refine ⟨_,analytic_transport ht hn,?_,finite_gauge (F.residue_finite hp)⟩
    rw [transport_center]
    exact (unitSpectrum_of_normalized (V.endBasis hf q).G.D.normalized).conjugate hn
  let L := turn⁻¹ • (V.endBasis hf none).G.D.L
  have hk := frobenius_analytic D.regular.1
  refine ⟨fun t => indices D.degree - transport D.K L 0 t,
    analyticAt_const.sub (analytic_transport hk D.invertible),?_,
    scaled_leading F.residue_infinity D.scaled hk D.invertible⟩
  change UnitSpectrum (indices D.degree - (indices D.degree - transport D.K L 0 0))
  rw [sub_sub_cancel,transport_center]
  exact (unitSpectrum_of_normalized (V.endBasis hf none).G.D.normalized).conjugate D.invertible

end
end ZilberPink.Coordinates.LogDegree
