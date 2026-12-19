import ZilberPink.RelativeLineOrbit
import ZilberPink.SplitCharactersSpread

/-!
# Independence of the marked point for finite matrix trace orbits

Changing the point conjugates the restricted representation
by parallel transport. The stable Betti inclusion criterion
allows an arbitrary choice of spread at the new point.
-/

namespace ZilberPink.Coordinates

open Set Function ProjectiveModel
noncomputable section

variable {A B : ModelObj} {z y : A.X} {r : ℕ} {V : Variation A.M r}

theorem FaithfulSpread.exists_at (D : FaithfulSpread A z) (y : A.X) : Nonempty (FaithfulSpread A y) := by
  letI := A.M.pathConnected_points
  let p := PathConnectedSpace.somePath (A.M.point y) (A.M.point z)
  have hi : Injective (D.regular_i.loops y) := by
    intro a b h
    apply (FundamentalGroup.fundamentalGroupMulEquivOfPath p).injective
    apply D.faithful
    exact (PathCover.map_change_point D.regular_i.onPoints p a).trans
      ((congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map D.regular_i.onPoints.continuous)) h).trans
        (PathCover.map_change_point D.regular_i.onPoints p b).symm)
  obtain ⟨E,g,he,hg,hf⟩ := A.exists_exact_spread_map D.S D.regular_i D.stableS y
  exact ⟨⟨E,he,E.faithful_of_map D.regular_i hi hg hf⟩⟩

theorem Variation.StableBetti.change_point (h : V.StableBetti z) (y : A.X) : V.StableBetti y := by
  obtain ⟨B,hB,f,hf,s,ρ,T,hi,ht⟩ := h
  letI := A.M.pathConnected_points
  let p := PathConnectedSpace.somePath (A.M.point y) (A.M.point z)
  let F := FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map hf.onPoints.continuous)
  let a := V.transportChange p
  have ha : Injective (T*a.l).mulVec := by
    intro u v h
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at h
    simpa only [Matrix.mulVec_mulVec,a.vl,Matrix.one_mulVec] using congrArg a.v.mulVec (hi h)
  refine ⟨B,hB,f,hf,s,ρ.comp F.toMonoidHom,T*a.l,ha,fun g => ?_⟩
  let u := FundamentalGroup.fundamentalGroupMulEquivOfPath p g
  have he : F (hf.loops y g) = hf.loops z u := (PathCover.map_change_point hf.onPoints p g).symm
  have hu : V.piMatrices (A.M.point z) u * a.l = a.l * V.piMatrices (A.M.point y) g := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    change (V.transportChange (p.symm.trans (γ.trans p))).l * a.l = a.l * (V.transportChange γ).l
    rw [V.transportChange_trans_mul,V.transportChange_symm,V.transportChange_trans_mul]
    change a.l * (V.transportChange γ).l * a.v * a.l = _
    rw [mul_assoc,a.vl,mul_one]
  change ρ (F (hf.loops y g)) * (T*a.l) = _
  rw [he,← Matrix.mul_assoc,ht,Matrix.mul_assoc,hu,Matrix.mul_assoc]

theorem Variation.StableBetti.pullback {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f)
    (h : V.StableBetti z) (t : B.X) : (V.pullback hf).StableBetti t := by
  obtain ⟨C,hC,g,hg,s,ρ,T,hi,ht⟩ := h.change_point (f t)
  refine ⟨C,hC,g ∘ f,hg.comp hf,s,ρ,T,hi,?_⟩
  have he : (hg.comp hf).loops t = (hg.loops (f t)).comp (hf.loops t) :=
    PathCover.loops_comp hg.onPoints hf.onPoints _
  rw [he,V.piMatrices_pullback]
  exact fun a => ht (hf.loops t a)

theorem FaithfulSpread.finite_iff_stableBetti (D : FaithfulSpread A z) (V : Variation A.M r) (t : A.X) :
    D.FiniteTraceOrbit V ↔ V.StableBetti t := by
  have he := V.finite_spread_iff_stableBetti (z := z) ⟨D⟩
  refine ⟨fun h => (he.mp ⟨D,h⟩).change_point t,fun h => ?_⟩
  obtain ⟨E,hE⟩ := he.mpr (h.change_point z)
  exact (E.finiteTraceOrbit_iff D V).mp hE

theorem FaithfulSpread.finite_iff_at (D : FaithfulSpread A z) (E : FaithfulSpread A y) (V : Variation A.M r) :
    D.FiniteTraceOrbit V ↔ E.FiniteTraceOrbit V :=
  (D.finite_iff_stableBetti V z).trans (E.finite_iff_stableBetti V z).symm

end
end ZilberPink.Coordinates
