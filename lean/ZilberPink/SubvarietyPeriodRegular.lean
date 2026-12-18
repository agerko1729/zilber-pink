import ZilberPink.CompactRegularPeriod
import ZilberPink.PeriodPieces

/-!
# Regular periods of an irreducible closed subvariety

Use countably many plots, including plots of lower-dimensional
strata, to cover the source. A Baire argument selects a plot
whose image is nonmeagre locally. In a separated neighborhood
of frames this gives a holomorphic retraction onto the lifted
image germ.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PolarizedQuotient ComplexGerms
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {Y : Subvariety X}

include V in
private theorem exists_plot_nonmeagre {T : Type} [TopologicalSpace T] {P : X → T} {U : Set X}
    (hn : ¬ IsMeagre (P '' ((Y : Set X) ∩ U))) :
    ∃ (d : ℕ) (f : Vec d → X), M.Plot f ∧ f 0 ∈ U ∧ (∀ᶠ t in 𝓝 0, f t ∈ (Y : Set X)) ∧
      ∀ W ∈ 𝓝 0, ¬ IsMeagre ((P ∘ f) '' W) := by
  obtain ⟨C, hc, he⟩ := V.countable_period_pieces Y
  have hsub : P '' ((Y : Set X) ∩ U) ⊆ ⋃ c ∈ C, (P ∘ c.g) '' (c.U ∩ c.g ⁻¹' U) := by
    rintro _ ⟨x, ⟨hx, hU⟩, rfl⟩
    obtain ⟨c, h, t, ht, rfl⟩ := he x hx
    exact mem_iUnion₂.mpr ⟨c, h, t, ⟨ht, hU⟩, rfl⟩
  obtain ⟨c, _, hm⟩ := exists_of_not_isMeagre_biUnion hc (fun h => hn (h.mono hsub))
  obtain ⟨t, ⟨ht, hU⟩, h⟩ := exists_nonmeagre_neighborhood_image hm
  let f := fun s => c.g (t + s)
  have h₀ : f 0 = c.g t := by simp [f]
  have ht' : Tendsto (fun s => t + s) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using (show Continuous (fun s => t + s) by fun_prop).tendsto 0
  refine ⟨c.d, f, c.plot t ht, h₀.symm ▸ hU, (ht'.eventually (c.isOpen.mem_nhds ht)).mono
    (fun _ h => c.lands _ h), fun W hW hme => ?_⟩
  have hs : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using (show Continuous (fun s => s - t) by fun_prop).tendsto t
  refine h _ (hs hW) (hme.mono ?_)
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u - t, hu, by simp [f]⟩

variable {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral)

include hQ hI

theorem exists_regular_subvariety_period [BaireSpace (V.polarizedPeriodImage hΓ Y)]
    {W : Set (Mat r)} (ho : IsOpen W)
    (hn : ∃ C : polarizedFrames V.weight V.label (V.Q z),
      C.val ∈ W ∧ PolarizedQuotient.mk Γ C ∈ V.polarizedPeriodImage hΓ Y) :
    ∃ D : polarizedFrames V.weight V.label (V.Q z),
      D.val ∈ W ∧ PolarizedQuotient.mk Γ D ∈ V.polarizedPeriodImage hΓ Y ∧
      LocallySeparated (V.polarizedPeriodImage hΓ Y) D ∧
      ∃ k, RegularAt (slicePreimage Γ D univ (V.polarizedPeriodImage hΓ Y)) 1 k ∧
        RegularQuotient (V.polarizedPeriodImage hΓ Y) (PolarizedQuotient.mk Γ D) k := by
  classical
  let A := V.polarizedPeriodImage hΓ Y
  letI := t2Space (w := V.weight) (a := V.label) Γ hQ hI
  obtain ⟨U, hUW, hu, hi, D, hD, hA⟩ := exists_separated_open hQ hI ho hn
  let Q := V.polarizedPeriodMap hΓ ∘ M.point
  have hmap : A = Q '' (Y : Set X) := V.polarizedPeriodImage_eq_image hΓ Y
  let P : X → A := fun x => if h : Q x ∈ A then ⟨Q x, h⟩ else ⟨PolarizedQuotient.mk Γ D, hA⟩
  have hP {x : X} (hx : x ∈ (Y : Set X)) : (P x).val = Q x := by
    have hh : Q x ∈ A := hmap.symm ▸ mem_image_of_mem Q hx
    simp only [P, dif_pos hh]
  let S : Set A := Subtype.val ⁻¹' (PolarizedQuotient.mk Γ '' (Subtype.val ⁻¹' U))
  have hS : IsOpen S := ((isOpenQuotientMap Γ hQ).isOpenMap _
    (hu.preimage continuous_subtype_val)).preimage continuous_subtype_val
  have hS' : S.Nonempty := ⟨⟨PolarizedQuotient.mk Γ D, hA⟩, D, hD, rfl⟩
  have hsub : S ⊆ P '' ((Y : Set X) ∩ P ⁻¹' S) := by
    intro y hy
    have hy' : y.val ∈ Q '' (Y : Set X) := hmap ▸ y.property
    obtain ⟨x, hx, he⟩ := hy'
    have hh : P x = y := Subtype.ext ((hP hx).trans he)
    exact ⟨x, ⟨hx, show P x ∈ S from hh.symm ▸ hy⟩, hh⟩
  obtain ⟨d, f, hf, ⟨C, hC, heq⟩, hy, hx⟩ := V.exists_plot_nonmeagre
    (fun h => not_isMeagre_of_isOpen hS hS' (h.mono hsub))
  have hc : Q (f 0) = PolarizedQuotient.mk Γ C := (hP hy.self_of_nhds).symm.trans heq.symm
  obtain ⟨F, hF, h₀, he⟩ := V.exists_centered_slice_plot hΓ hQ C hf hc
  have ht : Tendsto (fun t => C.val * F t) (𝓝 0) (𝓝 C.val) := by
    have h : ContinuousAt (fun t => C.val * F t) 0 := continuousAt_const.mul hF.continuousAt
    simpa only [h₀, mul_one] using h.tendsto
  have hh : ∀ᶠ t in 𝓝 0, ∃ ht : F t ∈ relativeSlice C A U,
      relativeClass C A U ⟨F t, ht⟩ = P (f t) := by
    filter_upwards [he, ht.eventually (hu.mem_nhds hC), hy] with t he ht hy
    have hv : {Q (f t)} ⊆ A := singleton_subset_iff.mpr ((hP hy) ▸ (P (f t)).property)
    exact ⟨⟨image_mono (preimage_mono hv) he, ht⟩,
      Subtype.ext ((lowerFrame_spec he).2.1.trans (hP hy).symm)⟩
  obtain ⟨O, hO, hopen, hmem⟩ := mem_nhds_iff.mp (hF.eventually_analyticAt.and hh)
  have him : (P ∘ f) '' O ⊆ relativeClass C A U '' (Subtype.val ⁻¹' (F '' O)) := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hm, he⟩ := (hO ht).2
    exact ⟨⟨F t, hm⟩, ⟨t, ht, rfl⟩, he⟩
  obtain ⟨R, hR, g, hg, he⟩ := exists_retraction_of_nonmeagre_image (p := relativeClass C A U)
    continuous_relativeClass hi.injective_relativeClass hopen (fun _ ht => (hO ht).1)
    (fun _ ht => (hO ht).2.choose) (fun h => hx _ (hopen.mem_nhds hmem) (h.mono him))
  obtain ⟨B, hb, hm, H, hH, hr⟩ := exists_centered_retraction hu hR hg he
  let T : sliceDomain B univ := ⟨1, ⟨by simp, fun _ _ _ => rfl, by simp⟩, mem_univ _⟩
  have hh : sliceClass Γ B univ T = PolarizedQuotient.mk Γ B :=
    congrArg (PolarizedQuotient.mk Γ) (Subtype.ext (mul_one _))
  have h₁ : 1 ∈ slicePreimage Γ B univ A := ⟨T, show sliceClass Γ B univ T ∈ A by rwa [hh], rfl⟩
  obtain ⟨k, h⟩ := exists_regularAt_of_retraction h₁ hH hr
  have hsep := hi.locallySeparated (hu.mem_nhds hb)
  exact ⟨B, hUW hb, hm, hsep, k, h, regularQuotient_of_locallySeparated hQ hsep h⟩

end ZilberPink.Coordinates.Variation
