import ZilberPink.HorizontalCoverRetraction

/-!
# Induction on a finite regular cover

Coordinates on the path covers give the full monodromy
matrix in coset coordinates, including its permutation part.
-/

namespace ZilberPink.Coordinates

open Function PathCover Set Arithmetic
noncomputable section

variable {A B : ModelObj} {r : ℕ} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hc : IsCoveringMap hf.onPoints) (z : A.X) (V : Variation A.M r)

include hc in
theorem Variation.exists_induced_cover (hfin : (f ⁻¹' {f z}).Finite) :
    ∃ (F : CosetFrames (hf.loops z).range) (ρ : (hf.loops z).range →* Square ℂ r)
      (W : Variation B.M (F.q*r)), W.weight = V.weight ∧
      (∀ g, ρ ((hf.loops z).rangeRestrict g) = V.piMatrices (A.M.point z) g) ∧
      W.piMatrices (B.M.point (f z)) = F.induce ρ := by
  let j := hf.loops z
  have hj : Injective j := loops_injective_cover hc (A.M.point z)
  letI : j.range.FiniteIndex := finite_index_of_finite_fiber hc (A.M.point z) hfin
  obtain ⟨F⟩ := exists_cosetFrames j.range
  let τ := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => hj (congrArg Subtype.val h),j.rangeRestrict_surjective⟩
  let e := homeoPath hf.onPoints hc (A.M.point z) (TraceBound.base_hasBasis A.smooth) (TraceBound.base_hasBasis B.smooth)
  let u : B.Universal (f z) → A.Universal z := e.symm
  have he (p : B.Universal (f z)) : imagePath hf.onPoints (u p) = p := e.apply_symm_apply p
  have hu (g : j.range) (p : B.Universal (f z)) : u (deck g.val p) = deck (τ.symm g) (u p) := by
    apply injective_imagePath hf.onPoints hc (A.M.point z)
    rw [he,imagePath_deck,he]
    exact congrArg (fun a => deck a p) (congrArg Subtype.val (τ.apply_symm_apply g)).symm
  let D := V.deckFiltration z
  let P : DeckFiltration B (f z) V.weight V.label (V.Q z) :=
    { H := D.H ∘ u
      polarized p := D.polarized (u p)
      horizontal b g hb hg heq := by
        let v := fun t => A.M.value (u (g t)).proj
        have ht : ContinuousAt (u ∘ g) 0 := e.symm.continuous.continuousAt.comp hg
        have hp : f ∘ v = b := funext fun t => congrArg B.M.value ((congrArg Total.proj (he (g t))).trans (heq t))
        obtain ⟨U,hU,hi⟩ := isLocallyInjective_iff_nhds.mp hc.isLocalHomeomorph.isLocallyInjective (A.M.point (v 0))
        have hv : A.M.Plot v := hf.plot_of_injective_lift (continuous_proj.continuousAt.comp ht) (hp.symm ▸ hb) hU hi
        exact D.horizontal v (u ∘ g) hv ht (fun _ => rfl) }
  let T := (V.integerPiMatrices z).comp τ.symm.toMonoidHom
  have hT (g : j.range) : P.Respects g.val ((T g).map (Int.castRingHom ℂ)) := by
    obtain ⟨h₁,h₂⟩ := V.deckFiltration_action z (τ.symm g)
    refine ⟨h₁,fun x p => ?_⟩
    change _ '' piece _ (D.H (u (deck g.val x))) p = _
    rw [hu]
    exact h₂ (u x) p
  obtain ⟨W,hw,_,_,hW⟩ := (Variation.exists_deckFiltration_iff (f z) (F.induce T)).mp
    ⟨P.induced F,P.induced_integral F T hT⟩
  let ρ := (V.piMatrices (A.M.point z)).comp τ.symm.toMonoidHom
  refine ⟨F,ρ,W,hw,fun g => congrArg (V.piMatrices (A.M.point z)) (τ.symm_apply_apply g),?_⟩
  apply MonoidHom.ext
  intro g
  rw [← W.integerPiMatrices_cast,hW]
  change (DirectImage.blocks (F.perm g) (fun t => T (F.entry g t))).map (Int.castRingHom ℂ) =
    DirectImage.blocks (F.perm g) (fun t => ρ (F.entry g t))
  rw [DirectImage.blocks_map]
  exact congrArg (DirectImage.blocks (F.perm g)) (funext fun t => V.integerPiMatrices_cast z (τ.symm (F.entry g t)))

end
end ZilberPink.Coordinates
