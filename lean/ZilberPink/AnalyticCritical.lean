import ZilberPink.AnalyticImageBoundary

/-!
# Critical values of a holomorphic map

Maximal minors cut out the nonsurjective locus. A countable
parametrization of those zeros reduces the critical values to
images of open sets on which the whole derivative is deficient.
-/

namespace ZilberPink.Coordinates

open Set Filter Function Module
open scoped Topology

variable {k d : ℕ} {S A U : Set (Vec k)} {W : Set (Vec d)} {F : Vec d → Vec k}

private theorem nonsurjective_iff_rank_lt (T : Vec d →L[ℂ] Vec k) :
    ¬ Surjective T ↔ finrank ℂ T.toLinearMap.range < k := by
  have he : Surjective T ↔ T.toLinearMap.range = ⊤ := LinearMap.range_eq_top.symm
  rw [he]
  constructor
  · intro h
    simpa using Submodule.finrank_lt h
  · intro h ht
    rw [ht] at h
    simp at h

theorem thinImage_of_rank_lt (ho : IsOpen W) (ha : AnalyticOnNhd ℂ F W)
    (hr : ∀ x ∈ W, finrank ℂ (fderiv ℂ F x).toLinearMap.range < k) : ThinImage (F '' W) :=
  thinImage_of_analytic ho ha fun x hx => (nonsurjective_iff_rank_lt _).mpr (hr x hx)

/-- The parameter dimension can vary with the member of the countable cover. -/
theorem eq_of_analytic_boundary (hc : Convex ℝ U) (hA : A ⊆ U) (ho : IsOpen (U \ A))
    (hn : (interior A).Nonempty) {C : Set (Parametrization k)} (hC : C.Countable)
    (ha : ∀ c ∈ C, IsOpen c.2.2 ∧ AnalyticOnNhd ℂ c.2.1 c.2.2 ∧
      ∀ x ∈ c.2.2, finrank ℂ (fderiv ℂ c.2.1 x).toLinearMap.range < k)
    (hsub : A \ interior A ⊆ ⋃ c ∈ C, c.2.1 '' c.2.2) : A = U := by
  refine eq_of_thin_boundary hc hA ho hn (ThinImage.biUnion hC ?_) hsub
  intro c hh
  exact thinImage_of_rank_lt (ha c hh).1 (ha c hh).2.1 (ha c hh).2.2

theorem analyticParametrizations_critical (ho : IsOpen W) (ha : AnalyticOnNhd ℂ F W) :
    AnalyticParametrizations {x ∈ W | ¬ Surjective (fderiv ℂ F x)} := by
  classical
  let A := fun t => LinearMap.toMatrix' (fderiv ℂ F t).toLinearMap
  have he (t) : (A t).rank = finrank ℂ (fderiv ℂ F t).toLinearMap.range := by
    have h : (A t).mulVecLin = (fderiv ℂ F t).toLinearMap :=
      LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
    change finrank ℂ (A t).mulVecLin.range = _
    rw [h]
  have hm (i j) : AnalyticOnNhd ℂ (fun t => A t i j) W := by
    intro t ht
    let v : Vec d := Pi.single j 1
    have hv : AnalyticAt ℂ (fun y => fderiv ℂ F y v) t :=
      ((ContinuousLinearMap.apply ℂ (Vec k) v).analyticAt _).comp (ha t ht).fderiv
    exact analyticAt_pi_iff.mp hv i
  let G (p : (Fin k → Fin k) × (Fin k → Fin d)) (t : Vec d) := ((A t).submatrix p.1 p.2).det
  have hg (p) : AnalyticOnNhd ℂ (G p) W := by
    intro t ht
    unfold G
    simp_rw [Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    exact Finset.analyticAt_fun_prod _ fun l _ => hm (p.1 (σ l)) (p.2 l) t ht
  have h (x) : ¬ Surjective (fderiv ℂ F x) ↔ ∀ p, G p x = 0 := by
    rw [nonsurjective_iff_rank_lt, ← he, ← not_le, FlagRank.rank_iff_minor]
    simp only [not_exists, not_not, Prod.forall, G]
  simp_rw [h]
  exact analytic_zero_parametrizations ho hg

theorem AnalyticParametrizations.thinImage (hp : AnalyticParametrizations W)
    (ha : AnalyticOnNhd ℂ F W) (hr : ∀ x ∈ W, ¬ Surjective (fderiv ℂ F x)) :
    ThinImage (F '' W) := by
  obtain ⟨C, hc, hC, he⟩ := hp
  let S := fun p : Parametrization d => (F ∘ p.2.1) '' p.2.2
  have h (p) (hp : p ∈ C) : ThinImage (S p) := by
    obtain ⟨ho, hf, hw⟩ := hC p hp
    refine thinImage_of_analytic ho (fun x hx => (ha _ (hw hx)).comp (hf x hx)) fun x hx hs => ?_
    rw [fderiv_comp x (ha _ (hw hx)).differentiableAt (hf x hx).differentiableAt] at hs
    apply hr _ (hw hx)
    intro v
    obtain ⟨t, ht⟩ := hs v
    exact ⟨fderiv ℂ p.2.1 x t, ht⟩
  have heq : F '' W = ⋃ p ∈ C, S p := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨p, hpc, y, hy, rfl⟩ := mem_iUnion₂.mp (he ht)
      exact mem_iUnion₂.mpr ⟨p, hpc, y, hy, rfl⟩
    · intro hz
      obtain ⟨p, hpc, y, hy, rfl⟩ := mem_iUnion₂.mp hz
      exact ⟨p.2.1 y, (hC _ hpc).2.2 hy, rfl⟩
  rw [heq]
  exact ThinImage.biUnion hc h

theorem thinImage_critical_values (ho : IsOpen W) (ha : AnalyticOnNhd ℂ F W) :
    ThinImage (F '' {x ∈ W | ¬ Surjective (fderiv ℂ F x)}) :=
  (analyticParametrizations_critical ho ha).thinImage (fun x hx => ha x hx.1) (fun _ hx => hx.2)

/-- Any boundary point supplied by an open holomorphic parameter domain
is a critical value, since a submersion fills a neighborhood. -/
theorem AnalyticParametrizations.exists_thin_boundary (ha : AnalyticParametrizations A) :
    ∃ S, ThinImage S ∧ A \ interior A ⊆ S := by
  obtain ⟨C, hc, hC, he⟩ := ha
  let S (p : Parametrization k) := p.2.1 '' {x ∈ p.2.2 | ¬ Surjective (fderiv ℂ p.2.1 x)}
  have ht (p) (hp : p ∈ C) : ThinImage (S p) :=
    thinImage_critical_values (hC p hp).1 (hC p hp).2.1
  refine ⟨_, ThinImage.biUnion hc ht, ?_⟩
  rintro y ⟨hy, hy'⟩
  obtain ⟨p, hp, t, hpt, rfl⟩ := mem_iUnion₂.mp (he hy)
  obtain ⟨ho, hf, hm⟩ := hC p hp
  refine mem_iUnion₂.mpr ⟨p, hp, t, ⟨hpt, fun hs => ?_⟩, rfl⟩
  apply hy'
  apply mem_interior_iff_mem_nhds.mpr
  rw [← (hf t hpt).hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs), Filter.mem_map]
  exact mem_of_superset (ho.mem_nhds hpt) hm

theorem AnalyticParametrizations.eq_of_interior (ha : AnalyticParametrizations A)
    (hc : Convex ℝ U) (hA : A ⊆ U) (ho : IsOpen (U \ A)) (hn : (interior A).Nonempty) :
    A = U := by
  obtain ⟨S, hs, ht⟩ := ha.exists_thin_boundary
  exact eq_of_thin_boundary hc hA ho hn hs ht

end ZilberPink.Coordinates
