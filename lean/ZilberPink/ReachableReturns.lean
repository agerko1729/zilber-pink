import ZilberPink.ReachableBox

/-!
# Unconditional coarse packets over a reachable region
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n} {P : ℕ → Finset (JetRing (n+n))}
namespace MaximalSystem
open Metric Set SheetReturns DiskMoments DiskMoments.FieldCover

theorem reachable_cover_returns (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ (y : ℕ → Vec n) (M : MaximalSystem L u y) (r D : ℕ → ℕ) (j : Fin (dimension M.s) ↪ Fin n),
      N.SeparatedAt 0 y ∧ N.prime =ᶠ[(L : Filter ℕ)] M.prime ∧ Subpower L r u ∧ Subpower L D u ∧
      ∀ᶠ a in (L : Filter ℕ), ∃ B : M.CoarseBox j a (max 1 (r a)) (D a),
        let U := ball (y a ∘ j) B.radius
        let T := N.reached a (P a) (Real.exp (-(r a:ℝ)))
        MapsTo B.sheet.lift U T ∧
        ∀ (q : ℕ) (E : CoeffField) [NumberField E], B.field ≤ E →
          ∀ (π : Fin n → Fin q) (H : Spec q) (b : ℕ) (C : CoordinateCover π b),
            C.Presented E H → (∀ v ∈ PrimeChart.locus H, v ∘ π ∈ PrimeChart.locus (N.prime a)) →
            N.region a (P a) ⊆ C.base → ∃ h : MapsTo B.sheet.lift U C.base,
              ∀ (p : BoxHilbert.Poly E (dimension M.s)), p ≠ 0 → ∀ i₀ : B.sheet.labels C h,
                let packet := fun i => {v ∈ B.sheet.liftedHits π (B.sheet.sheets C h) i | v ∘ π ∘ j ∈ U ∩ BoxHilbert.avoids p}
                (∀ i v, v ∈ packet i → v ∘ π ∈ T) ∧
                ∃ (A : Point E q) (d : ℕ), A.val ∈ PrimeChart.locus H ∩ packet i₀ ∧
                  ArithmeticCost (A.val ∘ π) d (D a*(5*D a+14)) ∧
                  ∀ (K : CoeffField) [NumberField K] (hK : A.field ≤ K) (i : B.sheet.labels C h),
                    1 ≤ A.mass hK (packet i) * (Module.finrank ℚ E * (b*D a) : ℕ) := by
  obtain ⟨y,M,r,hy,hm,hr,h⟩ := N.exists_reachable_box hu hP hx
  obtain ⟨j,D,hD,h⟩ := h _ (subpower_const hu 1)
  refine ⟨y,M,r,D,j,hy,hm,hr,hD,?_⟩
  filter_upwards [h,hm] with a h hm
  obtain ⟨B,hB⟩ := h
  refine ⟨B,hB,fun q E _ hE π H b C hC hh he => ?_⟩
  have h : MapsTo B.sheet.lift (ball (y a ∘ j) B.radius) C.base := fun _ h => he (hB h).1.target_mem
  refine ⟨h,fun p hp i => ⟨fun _ v hv => ?_,?_⟩⟩
  · rw [hv.1.2]
    exact hB hv.2.1
  obtain ⟨A,d,ha,hv,_,hc,ht⟩ := B.returns_of_covering C h hC hE hp (hm ▸ hh) i
  exact ⟨A,d,⟨ha.1,ha.2,hv⟩,hc,ht⟩

end MaximalSystem
end
end ZilberPink.Precision.Locus
