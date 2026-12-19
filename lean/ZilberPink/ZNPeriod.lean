import ZilberPink.ZNGrowth
import ZilberPink.ZNMap
import ZilberPink.ZNCircle
import ZilberPink.ZMLift
import ZilberPink.YPBasepoint

/-!
# A holomorphic parameter and a path to the reference fiber

Map the lifted exponential parameter into the path
space of the ambient base and prefix the chosen path.
No covering assumption on the ambient base is needed.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PathCover Energy.Hermitian Energy.Hermitian.EndCover
open Path.Homotopic.Quotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {U : Set ℂ} {r k : ℝ} {p : ℂ} {f : ℂ → X} {x y : M.Points}

theorem polynomialGrowth_of_parameter (ho : IsOpen U) (hc : PathConnectedSpace U)
    (hf : ∀ t ∈ U, M.HolomorphicCurveAt f t)
    (hk : k ≠ 0) (hm : MapsTo (param p r k) upper U) (ht : ∀ t, around p r t ∈ U)
    (η : Path y x) (γ : Path x x) (hγ : ∀ t, γ t = M.point (f (around p r t.val))) :
    PolynomialGrowth (V.transportChange ((η.trans γ).trans η.symm)).l := by
  let G : C(U,M.Points) := ⟨fun t => M.point (f t.val),continuous_iff_continuousAt.mpr fun t =>
    (hf t.val t.property).continuousAt.comp continuous_subtype_val.continuousAt⟩
  let w := EndAngle.start ht
  let a : FundamentalGroup U w := .fromPath (Path.Homotopic.Quotient.mk (EndAngle.turn ht))
  have hx : x = G w := γ.source.symm.trans (hγ 0)
  subst x
  have he : (EndAngle.turn ht).map G.continuous = γ := Path.ext (funext fun t => (hγ t).symm)
  let B := (FundamentalGroup.fundamentalGroupMulEquivOfPath η.symm).toMonoidHom.comp (FundamentalGroup.map G w)
  have hB : B a = .fromPath (Path.Homotopic.Quotient.mk ((η.trans γ).trans η.symm)) := by
    change (Path.Homotopic.Quotient.mk η.symm).symm.trans
      ((Path.Homotopic.Quotient.mk ((EndAngle.turn ht).map G.continuous)).trans
      (Path.Homotopic.Quotient.mk η.symm)) = Path.Homotopic.Quotient.mk ((η.trans γ).trans η.symm)
    rw [he,mk_trans,mk_trans,← mk_symm,Path.symm_symm,trans_assoc]
  obtain ⟨L⟩ := exists_lift hk (X := plane ho hc w) hm (EndAngle.peripheral_turn ho hc ht)
  let S := rebase η.symm ∘ imagePath G (w := w) ∘ L.L
  have hcS : ContinuousOn S upper :=
    ((rebase η.symm).continuous.comp (continuous_imagePath G)).comp_continuousOn L.cont
  let e := Homeomorph.refl M.Points
  have ha (z : ℂ) (hz : z ∈ upper) : M.HolomorphicCurveAt (fun t => M.value (e (S t).proj)) z := by
    refine ((hf _ (hm hz)).comp (analytic p r k z)).congr ?_
    filter_upwards [isOpen_upper.mem_nhds hz] with t ht
    exact congrArg f (L.coord t ht).symm
  have hp (l : ℕ) : S (Complex.I + ((l * stride k : ℝ) : ℂ)) = deck ((B a)^l) (S Complex.I) := by
    dsimp only [S,Function.comp_apply]
    rw [L.period (plane_rightDeck ho hc w)]
    change rebase η.symm (imagePath G (deck (a^l) (L.L Complex.I))) = _
    rw [imagePath_deck,rebase_deck,← map_pow]
    rfl
  have h := V.polynomialGrowth_of_halfplane e hcS ha hp
  rw [hB,V.loopMatrices_path] at h
  exact h

end ZilberPink.Coordinates.Variation
