import ZilberPink.TubeInductionFlags

/-!
# Inducing the vertical representation on an arithmetic model

The finite-index subgroup includes all vertical loops. Its
index is unchanged by passing to the algebraic model.
-/

namespace ZilberPink.Energy.Characters.Family.VerticalLift

open Function Set Coordinates PathCover TubeModel
noncomputable section

variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {q r : ℕ} {v : Fin q → RelativeLine.Site ht}
    {F : Family T.M.Points q} {x : T.M.Points} {V : Variation (AffineLine.model (F.X x).P) r}
    {J : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (F.X x).w)}
    (L : F.VerticalLift x V J) (h : Presents v F)

theorem onto_tubeLoops : Surjective (tubeLoops (x:=x) h) := by
  intro g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  let δ : Path ((obj v).M.point (marked (x:=x) h)) ((obj v).M.point (marked (x:=x) h)) :=
    γ.map h.homeo.symm.continuous
  have he : δ.map h.homeo.continuous = γ := rfl
  exact ⟨.fromPath (.mk δ),(congrArg (fun σ => FundamentalGroup.fromPath (.mk σ)) he).trans hγ⟩

theorem index_subgroup : (L.subgroup h).index = L.H.index :=
  L.H.index_comap_of_surjective (onto_tubeLoops h)

theorem tubeLoops_vertical (u : (F.X x).G) :
    tubeLoops h ((h.fiber_regular x).loops (ClosedFamily.mark (F.X x).w) (ClosedFamily.onClassical (F.X x).w u)) =
      F.vertical x u := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
  change FundamentalGroup.fromPath (.mk γ) = u at hγ
  subst u
  rfl

theorem exists_inclusion (hf : L.HasFlags h) :
    ∃ (W : WeightedVariation (obj v).M 0) (A : Matrix (Fin W.r) (Fin J.s) ℂ),
      W.r = L.H.index * J.s ∧ Injective A.mulVec ∧ ∀ g : (AffineLine.model (F.X x).P).Loops (ClosedFamily.mark (F.X x).w),
        (W.V.pullback (h.fiber_regular x)).piMatrices _ g * A = A * J.moving.variation.piMatrices _ g := by
  letI : (L.subgroup h).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,L.index_subgroup h]
    exact Subgroup.finiteIndex_iff.mp L.finite
  obtain ⟨D,hD⟩ := hf
  let ρ := L.extension.matrixAction.comp (L.intoTube h)
  let R : IntegralRepresentation ρ :=
    ⟨L.marking.e,L.marking.σ.comp (L.intoTube h),fun g => L.marking.compares _⟩
  have hρ : D.RationalAction ρ := fun g => ⟨L.isometry _,hD g⟩
  obtain ⟨W,A,hr,hi,hA⟩ := D.exists_induced hρ R
  rw [L.index_subgroup h] at hr
  refine ⟨W,A,hr,hi,fun g => ?_⟩
  let z := ClosedFamily.mark (F.X x).w
  obtain ⟨u,hu⟩ := ClosedFamily.onto_classical g
  let a := (h.fiber_regular x).loops z g
  have he : tubeLoops h a = F.vertical x u := by
    rw [show a = (h.fiber_regular x).loops z (ClosedFamily.onClassical (F.X x).w u) from congrArg _ hu.symm]
    exact tubeLoops_vertical h u
  let b : L.subgroup h := ⟨a,(show tubeLoops h a ∈ L.H from he.symm ▸ (L.incl u).property)⟩
  have hb : L.intoTube h b = L.incl u := Subtype.ext he
  have hm : (ρ b).map (algebraMap ℚ ℂ) = J.moving.variation.piMatrices _ g := by
    change L.act (L.intoTube h b) = _
    rw [hb,L.act_incl,←hu]
    rfl
  rw [W.V.piMatrices_pullback (h.fiber_regular x),← hm]
  exact hA b

end
end ZilberPink.Energy.Characters.Family.VerticalLift
