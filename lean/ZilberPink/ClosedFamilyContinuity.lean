import ZilberPink.ClosedFamilyContinuityPaths
import ZilberPink.ClosedFamilyContinuityStable

/-! Continuity of the periods in the common integral marking along a finite alphabet of fixed paths. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Set Filter Function Matrix Coordinates ClosedFamily PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {P : Finset ℂ} {x y : punctured P} {S : Set (Path x x)} {V : Variation (model P) r}
    {l : ℕ} {u : Fin l → ℂ} {E : Type*} [TopologicalSpace E] {J : Mat r → E}

variable (hs : S.Finite) (hg : Generates S) (hi : Injective u) (he : Finset.univ.image u=P) (γ : Path x y)

include hs hg hi he in
theorem near_parts (hV : V.FullMonodromyLie (smooth P) (ClosedFamily.mark x)) :
    NearReading V S u γ (PuncturedLine.parts V.label) :=
  nearReading_of_stable hs hg hi he γ (stable_parts hV)

include hs hg hi he in
theorem near_torus (hV : V.FullMonodromyLie (smooth P) (ClosedFamily.mark x)) (t : ℂ) :
    NearReading V S u γ (fun B => torusOperator V.weight V.label B t) :=
  nearReading_of_stable hs hg hi he γ (stable_torus hV t)

include hs hg hi he in
theorem near_adjoint {X : Mat r} {t : ℂ} (ht : t ≠ 0) (hx : X ∈ V.loopSpan (ClosedFamily.mark x)) :
    NearReading V S u γ (adjValue V.weight V.label t X) :=
  nearReading_of_stable hs hg hi he γ (stable_adjoint ht hx)

include hs hg hi he in
theorem near_lie_adjoint {X : Mat r} {t : ℂ} (ht : t ≠ 0) (hx : X ∈ lie (V.algebraicMonodromy (ClosedFamily.mark x))) :
    NearReading V S u γ (adjValue V.weight V.label t X) :=
  near_adjoint hs hg hi he γ ht (V.lie_le_loopSpan _ hx)

variable {γ}

theorem NearReading.fixed (h : NearReading V S u γ J) {O : Set E} (hO : O ∈ 𝓝 (J (along V γ))) :
    ∀ᶠ v in 𝓝 u, ∀ (D : Finset ℂ), Finset.univ.image v = D →
      ∀ (W : Variation (model D) r) (b c : punctured D) (f : Path x x → Path b b), Transported V x S W b f →
        ∀ δ : Path b c, (∀ t, (δ t).val = (γ t).val) → J (along W δ) ∈ O := by
  obtain ⟨R,hR,hh⟩ := h O hO
  filter_upwards [hh] with v hv D he W b c f hW δ hδ
  have hc : c.val = y.val := by simpa using hδ 1
  have h' := hv _ he _ b c f hW δ hδ c (.refl c) (fun _ => hc.symm ▸ Metric.mem_closedBall_self hR.le)
  rwa [along_refl] at h'

variable {I : Type*} {L : Filter I} {v : I → Fin l → ℂ} {D : I → Finset ℂ}
    {W : ∀ i, Variation (model (D i)) r} {b c d : ∀ i, punctured (D i)}
    {f : ∀ i, Path x x → Path (b i) (b i)} {δ : ∀ i, Path (b i) (c i)} {η : ∀ i, Path (c i) (d i)}

theorem NearReading.tendsto (h : NearReading V S u γ J) (hv : Tendsto v L (𝓝 u))
    (hD : ∀ᶠ i in L, Finset.univ.image (v i) = D i)
    (hW : ∀ᶠ i in L, Transported V x S (W i) (b i) (f i))
    (hδ : ∀ᶠ i in L, ∀ t, (δ i t).val = (γ t).val) :
    Tendsto (fun i => J (along (W i) (δ i))) L (𝓝 (J (along V γ))) := by
  intro O hO
  change ∀ᶠ i in L, J (along (W i) (δ i)) ∈ O
  filter_upwards [hv.eventually (h.fixed hO),hD,hW,hδ] with i hi hD hW hδ
  exact hi _ hD _ _ _ _ hW _ hδ

theorem NearReading.tendsto_trans (h : NearReading V S u γ J) (hv : Tendsto v L (𝓝 u))
    (hD : ∀ᶠ i in L, Finset.univ.image (v i) = D i)
    (hW : ∀ᶠ i in L, Transported V x S (W i) (b i) (f i))
    (hδ : ∀ᶠ i in L, ∀ t, (δ i t).val = (γ t).val)
    (hη : ∀ R : ℝ, 0 < R → ∀ᶠ i in L, ∀ t, (η i t).val ∈ Metric.closedBall y.val R) :
    Tendsto (fun i => J (along (W i) ((δ i).trans (η i)))) L (𝓝 (J (along V γ))) := by
  intro O hO
  obtain ⟨R,hR,hh⟩ := h O hO
  change ∀ᶠ i in L, J (along (W i) ((δ i).trans (η i))) ∈ O
  filter_upwards [hv.eventually hh,hD,hW,hδ,hη R hR] with i hi hD hW hδ hη
  exact hi _ hD _ _ _ _ hW _ hδ _ _ hη

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
