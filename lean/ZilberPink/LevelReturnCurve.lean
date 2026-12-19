import ZilberPink.LevelReturnCoarse
import ZilberPink.LevelReturnKernel

/-!
# Unconditional coarse returns for finite monodromy on arithmetic curves

There is no dimension restriction on the moving low system.
The marked level cover is constructed over a field of degree
polynomial in the size of the finite monodromy image.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Precision Locus Separation Metric SheetReturns

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

variable {m : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → Vec m}
    (N : MaximalSystem I u y) (ι : Fin (n+1) → Fin m)
open MvPolynomial

include hG hx in
theorem curve_coarse_packets (hy : ∀ᶠ a in (I : Filter ℕ), y a ∘ ι ∈ G.planeModel.F.affine)
    (hu : Tendsto u (I : Filter ℕ) atTop) {Q : ℕ → Finset (JetRing (m+m))}
    (hQ : LowHeightList I u Q) (hpos : ∀ᶠ a in (I : Filter ℕ), y a ∈ Locus.positive (Q a)) :
    ∃ (C t : ℕ) (f : JetRing m) (z : ℕ → Vec m) (T : MaximalSystem I u z) (r d : ℕ → ℕ),
      N.SeparatedAt 0 z ∧ N.prime =ᶠ[(I : Filter ℕ)] T.prime ∧ Subpower I r u ∧ Subpower I d u ∧
      ∀ s : ℕ → ℕ, Subpower I s u → ∃ (j : Fin (dimension T.s) ↪ Fin m) (D : ℕ → ℕ), Subpower I D u ∧
        ∀ᶠ a in (I : Filter ℕ), ∃ B : T.CoarseBox j a (max (s a) (r a)) (D a),
          let W := (N.chart a).regularOpen f
          let U := ball (z a ∘ j) B.radius
          let S := N.region a (insert (normTest f) (Q a))
          let R := N.reached a (insert (normTest f) (Q a)) (Real.exp (-(r a:ℝ)))
          y a ∈ W ∧ MapsTo B.sheet.lift U R ∧
          ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
            (ρ : M.LoopCompletion x →* H), Continuous ρ →
            ∃ (K : hG.KernelAt hx ρ) (J : CoeffField) (_ : NumberField J),
              Gaussian.field ≤ J ∧ K.field ≤ J ∧ finrank ℚ J ≤ d a * (C * Nat.card ρ.range ^ t) ∧
              ∃ hv : MapsTo (fun v => v ∘ ι) W K.cover.base,
                let A := K.cover.pullCoords hv
                ∃ hb : MapsTo B.sheet.lift U A.base, ∀ v : A.total, v.val ∘ Fin.castAdd _ = y a →
                  ∀ (p : BoxHilbert.Poly J (dimension T.s)), p ≠ 0 → B.JoinedPackets A hb S R v p := by
  obtain ⟨C,t,hK⟩ := hG.exists_level_kernel hx
  obtain ⟨K,_⟩ := hK Unit 1 continuous_const
  obtain ⟨f,z,T,r,d,he,hm,hr,hd,h⟩ := N.coarse_level_packets ι K.arithmetic_base hy hu hQ hpos
  refine ⟨C,t,f,z,T,r,d,he,hm,hr,hd,fun s hs => ?_⟩
  obtain ⟨j,D,hD,h⟩ := h s hs
  refine ⟨j,D,hD,?_⟩
  filter_upwards [h] with a h
  obtain ⟨B,he,_,hh,J,hJ,hg,hd,h⟩ := h
  letI := hJ
  refine ⟨B,he,hh,?_⟩
  intro H _ _ _ _ ρ hc
  obtain ⟨K,ht⟩ := hK H ρ hc
  haveI : NumberField ↥(J ⊔ K.field) := NumberField.of_module_finite ℚ _
  exact ⟨K,J ⊔ K.field,inferInstance,hg.trans le_sup_left,le_sup_right,
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul hd ht),
    h _ _ _ _ K.cover rfl K.arithmetic_cover⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
