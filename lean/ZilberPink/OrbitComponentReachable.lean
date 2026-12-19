import ZilberPink.OrbitComponentJoined
import ZilberPink.OrbitComponentField
import ZilberPink.OrbitComponentContainment
import ZilberPink.OrbitComponentPullEquations
import ZilberPink.ReachableBox

/-!
# Reaching coarse arithmetic packets on finite covers

The base sheet, its cost and a field of definition of the moving
prime are chosen before the covering map and its degree.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open Set SheetReturns RealSampling MvPolynomial

theorem reachable_component_returns (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    {P : ℕ → Finset (JetRing (n+n))} (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ (y : ℕ → Vec n) (M : MaximalSystem L u y) (r d : ℕ → ℕ),
      N.SeparatedAt 0 y ∧ N.prime =ᶠ[(L : Filter ℕ)] M.prime ∧ Subpower L r u ∧ Subpower L d u ∧
      ∀ s : ℕ → ℕ, Subpower L s u → ∃ (j : Fin (dimension M.s) ↪ Fin n) (D : ℕ → ℕ), Subpower L D u ∧
        ∀ᶠ a in (L : Filter ℕ), ∃ (B : M.CoarseBox j a (max (s a) (r a)) (D a))
          (E : CoeffField) (_ : NumberField E),
          let U := ball (y a ∘ j) B.radius
          let S := N.region a (P a)
          let T := N.reached a (P a) (Real.exp (-(r a:ℝ)))
          Gaussian.field ≤ E ∧ Module.finrank ℚ E ≤ d a ∧ MapsTo B.sheet.lift U T ∧
          ∀ (J : CoeffField) [NumberField J], E ≤ J → ∀ (f : JetRing n), (∀ e, f.coeff e ∈ J) →
            (∀ v ∈ S, eval v f ≠ 0) →
            let V := (N.chart a).regularOpen f
            ArithmeticPiece J V ∧
            ∀ (q : ℕ) (π : Fin n → Fin q) (b : ℕ) (C : CoordinateCover π b), C.base = V → ArithmeticPiece J C.total →
              ∃ hb : MapsTo B.sheet.lift U C.base, ∀ (z : C.total), z.val ∘ π = x a →
                ∀ (p : BoxHilbert.Poly J (dimension M.s)), p ≠ 0 → B.JoinedPackets C hb S T z p := by
  obtain ⟨y,M,r,hy,hm,hr,h⟩ := N.exists_reachable_box hu hP hx
  obtain ⟨d,hd,hE⟩ := N.exists_regular_field hu
  refine ⟨y,M,r,d,hy,hm,hr,hd,fun s hs => ?_⟩
  obtain ⟨j,D,hD,h⟩ := h s hs
  refine ⟨j,D,hD,?_⟩
  filter_upwards [h,hm,hE] with a h hm he
  obtain ⟨B,hB⟩ := h
  obtain ⟨E,hE,he,hd,h⟩ := he
  refine ⟨B,E,hE,he,hd,hB,fun J _ hJ f hf hn => ?_⟩
  obtain ⟨hv,ho,hr⟩ := h J hJ f hf
  refine ⟨hv,fun q π b C hC hc => ?_⟩
  have hS : N.region a (P a) ⊆ C.base := hC.symm ▸ N.region_subset_open (P a) f hn
  have hT : N.reached a (P a) (Real.exp (-(r a:ℝ))) ⊆ N.region a (P a) := fun _ h => h.1.target_mem
  have hb : MapsTo B.sheet.lift (ball (y a ∘ j) B.radius) C.base := fun _ h => hS (hT (hB h))
  refine ⟨hb,fun z hz p hp => ?_⟩
  have h : JoinedIn (N.region a (P a)) (z.val ∘ π) (y a) := by
    rw [hz,← B.sheet.center]
    exact (hB (mem_ball_self B.sheet.pos)).1
  have hh : C.base ⊆ PrimeChart.locus (M.prime a) := fun _ hv => hm ▸ (hC ▸ hv).1
  haveI : PreconnectedSpace C.base := isPreconnected_iff_preconnectedSpace.mp (hC.symm ▸ ho)
  exact B.returns_joined C hb hc (fun v hv => ⟨_,hC.symm ▸ hr v (hC ▸ hv)⟩)
    (he.trans hJ) hh hS hT hB z h hp

end
end ZilberPink.Precision.Locus.MaximalSystem
