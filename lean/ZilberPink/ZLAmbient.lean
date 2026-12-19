import ZilberPink.ZLBase
import ZilberPink.ProjectiveDensity

/-!
# Arithmetic equations for the normalized affine chart
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (hM : M.StableOverAlgebraics) (j : Fin n)

include hM in
theorem StableOverAlgebraics.exists_chart_equations :
    ∃ E : Finset (JetRing n), (∀ q ∈ E, ∀ d, IsAlgebraic ℚ (q.coeff d)) ∧
      Ideal.span (E : Set (JetRing n)) = M.chartIdeal j univ := by
  let I := M.chartIdeal j univ
  let A := {q : JetRing n | q ∈ I ∧ ∀ d, IsAlgebraic ℚ (q.coeff d)}
  have hm (σ : ArithmeticAut) (q : JetRing n) (hq : q ∈ I) : MvPolynomial.map σ.toRingHom q ∈ I := by
    apply (M.mem_chartIdeal _ _ _).mpr
    intro x _ hx
    obtain ⟨hj,he⟩ := hM.chart_act σ.symm hx
    have hh : σ.toRingHom ∘ M.chart j (hM.act σ.symm x) = M.chart j x := by
      rw [he]
      exact funext fun i => σ.apply_symm_apply _
    rw [← hh,← MvPolynomial.map_eval,(M.mem_chartIdeal _ _ _).mp hq _ (mem_univ _) hj,map_zero]
  have hspan : I ≤ Ideal.span A := by
    intro q hq
    let S := q.support
    let U := (I.restrictScalars ℂ).comap (formOn S)
    have hf (σ : ArithmeticAut) (v : S → ℂ) (hv : v ∈ U) : σ ∘ v ∈ U := by
      have he : MvPolynomial.map σ.toRingHom (formOn S v) = formOn S (σ ∘ v) := by
        change MvPolynomial.map σ.toRingHom (∑ e : S, monomial e.val (v e)) = _
        rw [map_sum]
        simp only [map_monomial]
        rfl
      change formOn S (σ ∘ v) ∈ I
      rw [← he]
      exact hm σ _ hv
    have hU := span_algebraic_of_finite_orbit U ((finite_singleton (U : Set (S → ℂ))).subset (by
      rintro _ ⟨σ,rfl⟩
      apply Subset.antisymm
      · rintro _ ⟨v,hv,rfl⟩
        exact hf σ v hv
      exact fun v hv => ⟨σ.symm ∘ v,hf σ.symm v hv,funext fun i => σ.apply_symm_apply (v i)⟩))
    have he : U ≤ ((Ideal.span A).restrictScalars ℂ).comap (formOn S) := by
      rw [← hU,Submodule.span_le]
      exact fun v hv => Ideal.subset_span ⟨hv.1,algebraic_formOn hv.2⟩
    have ht : formOn S (fun i => q.coeff i.val) ∈ Ideal.span A :=
      he (show formOn S (fun i => q.coeff i.val) ∈ I by rw [formOn_coeff]; exact hq)
    rwa [formOn_coeff] at ht
  obtain ⟨E,hE,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset A).mp
    (IsNoetherian.noetherian (Ideal.span A))
  refine ⟨E,fun q hq => (hE hq).2,?_⟩
  refine he.symm.trans ?_
  exact le_antisymm (Ideal.span_le.mpr fun _ h => h.1) hspan

variable {j} [IrreducibleSpace X] {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {Z : ℕ → Subvariety X} {x : ℕ → X} (B : BaseLocus (M := M) L u j Z x)

include hM in
theorem BaseLocus.ambient_of_mem
    (hmemb : ∀ᶠ a in (L : Filter ℕ), x a ∈ (Z a : Set X) ∧ M.rep (x a) j ≠ 0) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (M.chart j (x a)),
      (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → w ∈ M.affinePiece j (whole X) := by
  obtain ⟨E,hE,he⟩ := hM.exists_chart_equations j
  have hv (q) (hq : q ∈ E) : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (M.chart j (x a)),
      (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → eval w q = 0 := by
    have hm : q ∈ M.chartIdeal j univ := he ▸ Ideal.subset_span hq
    apply B.N.local_zero hu (fun _ => q) (lowHeight_const hu (hE q hq))
    exact hmemb.mono fun a ha => (M.mem_chartIdeal _ _ _).mp hm _ (mem_univ _) ha.2
  filter_upwards [(eventually_all_finset E).mpr hv,hmemb] with a ha hx
  have ht := M.eventually_affinePiece j (whole X) ⟨x a,mem_univ _,hx.2⟩ hx.2
  filter_upwards [ht,(eventually_all_finset E).mpr ha] with w hw heq hz
  apply hw
  have hm : M.chartIdeal j univ ≤ RingHom.ker (eval w) := by
    rw [← he,Ideal.span_le]
    exact fun q hq => heq q hq hz
  exact hm

include hM in
theorem BaseLocus.ambient (h : M.BaseSamples L u g j Z x) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (M.chart j (x a)),
      (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → w ∈ M.affinePiece j (whole X) :=
  B.ambient_of_mem hM h.mem hu

end
end ZilberPink.Coordinates.ProjectiveModel
