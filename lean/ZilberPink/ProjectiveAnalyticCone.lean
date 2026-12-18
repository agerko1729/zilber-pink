import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.RingTheory.Polynomial.Basic
import ZilberPink.AnalyticCone
import ZilberPink.AnalyticZeroSet
import ZilberPink.ProjectiveCompact

/-!
# The cone over a projective analytic set

In the ambient vector space the local equations consist of
the equations of the model and those of the analytic set
evaluated at affine coordinate ratios.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter Set
open scoped Topology

variable {n : ℕ}

theorem AlgebraicCone.zerosAt {C : Set (Vec n)} (h : AlgebraicCone C) (v : Vec n) :
    ZerosAt C v := by
  classical
  obtain ⟨E, rfl⟩ := h.1
  have hf : (Ideal.span E).FG := IsNoetherian.noetherian _
  obtain ⟨F, hF⟩ := hf
  let g := fun p (w : Vec n) => MvPolynomial.eval w p
  refine ⟨F.image g, ?_, Eventually.of_forall fun w => ?_⟩
  · intro f hf
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  · simp only [Finset.forall_mem_image]
    let K := RingHom.ker (MvPolynomial.eval w)
    change E ⊆ K ↔ (F : Set (MvPolynomial (Fin n) ℂ)) ⊆ K
    rw [← Ideal.span_le, ← Ideal.span_le, hF]

namespace ProjectiveModel

variable {X : Type*} [TopologicalSpace X] (M : ProjectiveModel X n)

/-- The affine cone over a subset of the model, including its vertex. -/
def coneOf (A : Set X) : Set (Vec n) :=
  {v | v = 0 ∨ ∃ x ∈ A, ∃ c : ℂ, c ≠ 0 ∧ v = c • M.rep x}

theorem coneOf_subset_repCone (A : Set X) : M.coneOf A ⊆ M.repCone := by
  rintro _ (h | ⟨x, _, h⟩)
  · exact Or.inl h
  · exact Or.inr ⟨x, h⟩

@[simp] theorem rep_mem_coneOf (A : Set X) (x : X) : M.rep x ∈ M.coneOf A ↔ x ∈ A := by
  constructor
  · rintro (h | ⟨y, hy, c, hc, he⟩)
    · exact (M.nonzero x h).elim
    · exact (M.injective x y c hc he).symm ▸ hy
  · exact fun h => Or.inr ⟨x, h, 1, one_ne_zero, (one_smul ℂ _).symm⟩

variable {M} {A : Set X}

/-- No smoothness is needed when local chart equations are supplied. -/
theorem ChartAnalyticSet.analyticCone (hA : M.ChartAnalyticSet A) (hp : M.Projective) :
    AnalyticCone (M.coneOf A) := by
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · rintro v (rfl | ⟨x, hx, c, hc, rfl⟩) a
    · exact Or.inl (smul_zero a)
    by_cases ha : a = 0
    · exact Or.inl (by rw [ha, zero_smul])
    exact Or.inr ⟨x, hx, a * c, mul_ne_zero ha hc, smul_smul _ _ _⟩
  · intro v hv
    by_cases hv' : v ∈ M.repCone
    swap
    · apply ZerosAt.empty.congr
      filter_upwards [(AlgebraicCone.isClosed hp).isOpen_compl.mem_nhds hv'] with w hw
      exact iff_of_false (fun h => h) (fun h => hw (M.coneOf_subset_repCone A h))
    obtain ⟨x, c, hc, rfl⟩ := hv'.resolve_left hv
    obtain ⟨j, hj, F, ha, he⟩ := hA x
    let q := fun w : Vec n => fun i => w i / w j
    have hq (y : X) (a : ℂ) (ha : a ≠ 0) : q (a • M.rep y) = M.chart j y :=
      funext fun _ => mul_div_mul_left _ _ ha
    have hq' : AnalyticAt ℂ q (c • M.rep x) :=
      analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_id i).div
        (analyticAt_pi_iff.mp analyticAt_id j) (mul_ne_zero hc hj)
    have hF : ZerosAt {u | ∀ f ∈ F, f u = 0} (M.chart j x) :=
      ⟨F, ha, Eventually.of_forall fun _ => Iff.rfl⟩
    apply ((AlgebraicCone.zerosAt hp _).inter (hF.preimage hq' (hq x c hc))).congr
    filter_upwards [he.lift_rep hc, eventually_ne_nhds hv] with w hw hn
    constructor
    · rintro ⟨hr, hzero⟩
      obtain ⟨y, a, ha, rfl⟩ := hr.resolve_left hn
      have hy := (hw y a ha rfl).2
      rw [← hq y a ha] at hy
      exact Or.inr ⟨y, hy.mpr hzero, a, ha, rfl⟩
    · intro h
      refine ⟨M.coneOf_subset_repCone A h, ?_⟩
      obtain ⟨y, hy, a, ha, rfl⟩ := h.resolve_left hn
      change ∀ f ∈ F, f (q (a • M.rep y)) = 0
      rw [hq y a ha]
      exact (hw y a ha rfl).2.mp hy

/-- Algebraicity of analytic cones in this ambient dimension
implies Zariski closedness of projective analytic sets. -/
theorem ChartAnalyticSet.isClosed_of_cones (hA : M.ChartAnalyticSet A) (hp : M.Projective)
    (h : ∀ S : Set (Vec n), AnalyticCone S → AlgebraicCone S) : IsClosed A :=
  (M.closed_iff A).mpr ⟨M.coneOf A, h _ (hA.analyticCone hp), Set.ext fun x => (M.rep_mem_coneOf A x).symm⟩

theorem PlotAnalyticSet.isClosed_of_cones {d : ℕ} (hA : M.PlotAnalyticSet A)
    (hp : M.Projective) (hs : M.SmoothOfDim d)
    (h : ∀ S : Set (Vec n), AnalyticCone S → AlgebraicCone S) : IsClosed A :=
  (hA.local_equations hs).isClosed_of_cones hp h

end ProjectiveModel
end ZilberPink.Coordinates
