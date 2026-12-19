import ZilberPink.TRFrozen

/-!
# Tangent kernels of representations of joint point groups

Two regular functions agreeing on the group have the same
derivative on its Lie algebra. When a representation preserves
orbit rank, any infinitesimal element it kills preserves the flag.
-/

namespace ZilberPink.Coordinates

open scoped Matrix.Norms.Elementwise Topology
open Set Filter

variable {r s t u : ℕ}

theorem RegularHom.derivative_projection {G : Set (Mat r)} {H : Set (Mat s)}
    {φ : Mat r → Mat t} {ψ : Mat s → Mat u} (hφ : RegularHom G φ) (hψ : RegularHom H ψ)
    (P : MTQuotient r s) (Q : MTQuotient t u) (hc : ∀ A ∈ G, Q.l (φ A) = ψ (P.l A))
    {T : Mat r} (ht : T ∈ lie G) :
    Q.l (fderiv ℂ φ 1 T) = fderiv ℂ ψ 1 (P.l T) := by
  obtain ⟨f, h₀, hm, hd⟩ := ht
  have hf : HasDerivAt f T 0 := by
    change HasDerivAt (fun z i j => f z i j) (fun i j => T i j) 0
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    rw [← (hd i j).2]
    exact (hd i j).1.differentiableAt.hasDerivAt
  let L := P.l.toContinuousLinearMap
  let R := Q.l.toContinuousLinearMap
  have ha : HasFDerivAt φ (fderiv ℂ φ 1) (f 0) := by
    rw [h₀]
    exact (hφ.analyticAt (by simp)).differentiableAt.hasFDerivAt
  have hb : HasFDerivAt ψ (fderiv ℂ ψ 1) ((L ∘ f) 0) := by
    change HasFDerivAt ψ _ (P.l (f 0))
    rw [h₀,P.l_one]
    exact (hψ.analyticAt (by simp)).differentiableAt.hasFDerivAt
  have he : R ∘ (φ ∘ f) =ᶠ[𝓝 0] ψ ∘ (L ∘ f) := hm.mono fun z hz => hc (f z) hz
  exact (R.hasFDerivAt.comp_hasDerivAt 0 (ha.comp_hasDerivAt 0 hf)).unique
    ((hb.comp_hasDerivAt 0 (L.hasFDerivAt.comp_hasDerivAt 0 hf)).congr_of_eventuallyEq he)

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {x : X}
    {V : Variation M r} {W : Variation M s} {U : Variation M t}

theorem ChartRepresentation.ker_le_parabolic {φ : Mat r → Mat s} (h : V.ChartRepresentation W x x φ x)
    (he : V.pointOrbitRank x = W.pointOrbitRank x) :
    V.pointLieSpace x ⊓ (fderiv ℂ φ 1).toLinearMap.ker ≤ parabolicSpace V.label (V.H x x) := by
  let K := V.pointLieSpace x ⊓ (fderiv ℂ φ 1).toLinearMap.ker
  let F := parabolicSpace V.label (V.H x x)
  have hk : Filtered.rank F K = 0 := (h.projection.increment h.1).symm.trans (sub_eq_zero.mpr he)
  unfold Filtered.rank at hk
  have hi : K ⊓ F = K := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
  exact inf_eq_left.mp hi

theorem ChartQuotient.compose_representation {P : MTQuotient r s} {φ : Mat s → Mat t}
    (hp : V.ChartQuotient W x x P x) (hw : V.weight = W.weight) (hq : W.ChartRepresentation U x x φ x) :
    ∃ F : Mat r → Mat t, V.ChartRepresentation U x x F x ∧ ∀ A ∈ V.markedGroup x x, F A = φ (P.l A) := by
  obtain ⟨hi,hj,h,he⟩ := hp.representation hw
  obtain ⟨_,hl,k,hk⟩ := hq
  obtain ⟨F,hF⟩ := RegularHom.exists_composite h.regular k.regular
  have hb := (V.polarized x x hi).basis
  obtain ⟨hr,ht⟩ := hF (V.markedGroup_rational hi) h k (h.maps_pointGroup hb (W.polarized x x hj).basis he)
  refine ⟨F,⟨hi,hl,hr,fun z hz => ?_⟩,fun _ ha => ht ha⟩
  rw [ht (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hb hz)), Function.comp_apply, he z hz, hk z hz]

theorem ChartRepresentation.projected_ker {Y : Variation M u} {P : MTQuotient r s} {Q : MTQuotient t u}
    {φ : Mat r → Mat t} {ψ : Mat s → Mat u}
    (h : V.ChartRepresentation U x x φ x) (k : W.ChartRepresentation Y x x ψ x)
    (p : V.ChartQuotient W x x P x) (hw : V.weight = W.weight)
    (hc : ∀ A ∈ V.markedGroup x x, Q.l (φ A) = ψ (P.l A)) (he : W.pointOrbitRank x = Y.pointOrbitRank x)
    {A : Mat r} (ha : A ∈ V.pointLieSpace x) (hz : fderiv ℂ φ 1 A = 0) :
    P.l A ∈ parabolicSpace W.label (W.H x x) := by
  apply k.ker_le_parabolic he
  constructor
  · have hm : (V.pointLieSpace x).map P.l = W.pointLieSpace x := (p.projection hw).2.2.1
    rw [← hm]
    exact ⟨A,ha,rfl⟩
  · change fderiv ℂ ψ 1 (P.l A) = 0
    rw [← h.2.2.1.derivative_projection k.2.2.1 P Q hc ha,hz,map_zero]

end Variation
end ZilberPink.Coordinates
