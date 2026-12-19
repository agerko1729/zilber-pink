import ZilberPink.BBTFactor
import ZilberPink.StalkSplittingLocus

/-!
# Algebraic period factors under a change of pointwise splitting
-/

namespace ZilberPink.Coordinates.StalkVariation

open Function Set Filter DomainQuotient
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {Γ : Subgroup (RationalChange r)}
    (D : StalkVariation M r) {H K : X → X → Mat r} (h : D.Splits H) (k : D.Splits K)
    [IrreducibleSpace X] {z : X}
    (hh : (D.system h).monodromyGroup z ≤ Γ) (hk : (D.system k).monodromyGroup z ≤ Γ)

theorem splitting_polarized_map :
    (D.system h).polarizedPeriodMap hh = (D.system k).polarizedPeriodMap hk := by
  funext x
  apply PolarizedQuotient.forget_injective Γ
  exact ((D.system h).forget_polarizedPeriodMap hh x).trans
    ((congrFun (D.splitting_map h k hh hk) (M.value x)).trans ((D.system k).forget_polarizedPeriodMap hk x).symm)

/-- Both the regular map and its target can be kept unchanged. -/
theorem splitting_factor (hs : M.Smooth) (F : (D.system h).AlgebraicPeriodFactor hs hh N) :
    ∃ G : (D.system k).AlgebraicPeriodFactor hs hk N, G.f = F.f := by
  let Good (S : Set (polarizedFrames D.weight D.label (D.Q z))) :=
    ∃ e : N.Points → DomainQuotient Γ S, Topology.IsClosedEmbedding e ∧
      (∀ x, (e (N.point (F.f x))).val = (D.system k).polarizedPeriodMap hk (M.point x)) ∧
      ∀ t, ∃ (j : Fin m) (l : ℕ) (L : EmbeddingChart (e (N.point t)) l)
        (g : Vec m → Vec l) (b : Vec l → Vec m),
        N.rep t j ≠ 0 ∧ AnalyticAt ℂ g (N.chart j t) ∧ AnalyticAt ℂ b (L.coord (e (N.point t))) ∧
        ∀ᶠ u in 𝓝 (N.point t), g (N.chart j (N.value u)) = L.coord (e u) ∧
          b (L.coord (e u)) = N.chart j (N.value u)
  have he : Good ((D.system h).hodgeDomain z) := by
    refine ⟨F.embed,F.closed,?_,F.germs⟩
    intro x
    rw [F.eq_map,← D.splitting_polarized_map h k hh hk]
    rfl
  rw [D.splitting_domain h k] at he
  obtain ⟨e,hc,hf,hg⟩ := he
  exact ⟨⟨F.f,F.regular,e,hc,fun x => Subtype.ext (hf x),hg⟩,rfl⟩

end
end ZilberPink.Coordinates.StalkVariation
