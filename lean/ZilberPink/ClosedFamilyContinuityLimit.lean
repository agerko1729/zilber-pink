import ZilberPink.ClosedFamilyGaugeDeck
import ZilberPink.ClosedFamilyContinuityUniqueness
import ZilberPink.ClosedFamilyContinuitySection
import ZilberPink.ClosedFamilyClosure

/-! In fixed integral coordinates a single full reference realization forces convergence of the splittings on every common disk. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover Arithmetic

variable {A : ModelObj} {z : A.X} {V U : Variation A.M r}

theorem loopMap_of_rep (he : V.integerPiMatrices z=U.integerPiMatrices z) : V.LoopMap U z LinearMap.id := by
  intro γ
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  change V.piMatrices _ g = U.piMatrices _ g
  rw [←V.integerPiMatrices_cast,←U.integerPiMatrices_cast,he]

theorem common_weilFrame (q : A.Universal z) :
    ∃ δ : Path (A.M.point (A.M.value q.proj)) (A.M.point z),
      ∀ W : Variation A.M r, (W.transportedFrame δ).val = W.weilFrame q := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective q.path
  let δ := (γ.map (Homeomorph.refl A.M.Points).continuous).symm
  have hf (W : Variation A.M r) : (W.transportedFrame δ).val = W.weilFrame q := by
    change (W.transportChange δ).l * _ = (W.backChange q).l * _
    rw [Variation.backChange,←hγ,W.arcChange_mk,←W.transportChange_symm]
    rfl
  exact ⟨δ,hf⟩

theorem same_weilFrame (hV : V.FullMonodromyLie A.smooth z) (hw : V.weight=U.weight)
    (ha : V.label=U.label) (hq : V.Q z=U.Q z)
    (he : V.integerPiMatrices z=U.integerPiMatrices z) (q : A.Universal z) :
    parts V.label (U.weilFrame q) = parts V.label (V.weilFrame q) := by
  have hl := loopMap_of_rep he
  obtain ⟨δ,hf⟩ := common_weilFrame (r:=r) q
  apply equal_marked_splitting hl hw ha hV (V.polarized_weilFrame q)
  · rw [hw,ha,hq]; exact U.polarized_weilFrame q
  · rw [←hf]; exact V.torus_transportedFrame δ
  intro t ht
  rw [←hf,←hf]
  exact V.joint_transported_torus U hw δ ht

theorem deck_parts_unique (hV : V.FullMonodromyLie A.smooth z)
    (D : DeckFiltration A z V.weight V.label (V.Q z))
    (h : D.IntegralAction (V.integerPiMatrices z)) (q : A.Universal z) :
    parts V.label (D.H q) = parts V.label (V.weilFrame q) := by
  letI := A.M.pathConnected_points
  obtain ⟨S⟩ := exists_deckSections (A.M.point z) (TraceBound.base_hasBasis A.smooth)
  rw [←section_parts D h S]
  exact same_weilFrame (U:=D.variation _ h S) hV rfl rfl rfl (D.integerPi_eq _ h S).symm q

theorem loopSpan_le_image : V.loopSpan z ≤ Submodule.span ℂ (Set.range (imageMatrix (A:=A) (V.integerPiMatrices z))) := by
  apply Submodule.span_mono
  rintro _ ⟨e,⟨γ,rfl⟩,rfl⟩
  let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  exact ⟨g,V.integerPiMatrices_cast z g⟩

theorem reference_span (hV : V.FullMonodromyLie A.smooth z) :
    torusOperator V.weight V.label (V.H z z) Complex.I ∈
      Submodule.span ℂ (Set.range (imageMatrix (A:=A) (V.integerPiMatrices z))) := by
  have he := loopSpan_le_image (V:=V) (z:=z)
  exact he (V.algebraicMonodromy_le_loopSpan z
    (hV.torus_le_at z (torusOperator_mem _ _ _ (V.polarized z z (V.covers z)).basis Complex.I_ne_zero)))

variable {α : Type} {l : Filter α} {H : α → A.Universal z → Mat r} {c : A.Universal z → ℂ}

theorem HasDisk.joint {q : A.Universal z} {B : Mat r} (hh : HasDisk c l w a Q H q)
    (hc : Continuous c) (hb : Bounded l w a Q (fun i => H i q)) (hB : Polarized w a Q B)
    (ht : Tendsto (fun i => parts a (H i q)) l (𝓝 (parts a B))) :
    Tendsto (fun t : α × A.Universal z => parts a (H t.1 t.2)) (l ×ˢ 𝓝 q) (𝓝 (parts a B)) := by
  obtain ⟨U,b,ho,hx,hu,hv⟩ := hh
  have hp := parts_local (ho.mem_nhds hx) hv (by simpa only [Function.comp_apply,hu.self_of_nhds] using hb)
    hB (by simpa only [Function.comp_apply,hu.self_of_nhds] using ht)
  have hg : Tendsto (fun t : α × A.Universal z => (t.1,c t.2)) (l ×ˢ 𝓝 q) (l ×ˢ 𝓝 (c q)) :=
    tendsto_fst.prodMk ((hc.tendsto q).comp tendsto_snd)
  apply (hp.comp hg).congr'
  filter_upwards [tendsto_snd.eventually hu] with p hp
  simp only [Function.comp_apply,hp]

theorem tendsto_deck (hV : V.FullMonodromyLie A.smooth z) (hc : Continuous c) (ha : IsCoordinate c)
    (hh : ∀ q, HasDisk c l V.weight V.label (V.Q z) H q)
    (he : ∀ᶠ i in l, Equivariant (V.Q z) (V.integerPiMatrices z) (H i)) (q : A.Universal z) :
    Tendsto (fun t : α × A.Universal z => parts V.label (H t.1 t.2)) (l ×ˢ 𝓝 q)
      (𝓝 (parts V.label (V.weilFrame q))) := by
  have hb := bounded_deck hc hh he (V.polarized _ _ (V.covers _)) (reference_span hV)
  have ht : Tendsto (fun i => parts V.label (H i q)) l (𝓝 (parts V.label (V.weilFrame q))) := by
    obtain ⟨K,hK,h⟩ := (hb q).compact (hh q).polarized
    apply hK.tendsto_nhds_of_unique_mapClusterPt h
    intro P _ hP
    obtain ⟨L,hL,hq⟩ := mapClusterPt_iff_ultrafilter.mp hP
    have hk (p) : HasDisk c (L : Filter α) V.weight V.label (V.Q z) H p := by
      obtain ⟨U,b,ho,hx,hu,hv⟩ := hh p
      exact ⟨U,b,ho,hx,hu,hv.filter_mono hL⟩
    have hu (p) : Bounded (L:Filter α) V.weight V.label (V.Q z) (fun i => H i p) := by
      obtain ⟨C,hC,hc⟩ := hb p
      exact ⟨C,hC,hc.filter_mono hL⟩
    obtain ⟨D,hD,hd⟩ := exists_filtration_limit ha hk (he.filter_mono hL) hu
    exact (tendsto_nhds_unique hq (hd q)).trans (deck_parts_unique hV D hD q)
  exact (hh q).joint hc (hb q) (V.polarized_weilFrame q) ht

end
end ZilberPink.Coordinates.ClosedFamily
