import ZilberPink.BandRegionMove
import ZilberPink.BandRegionFine
import ZilberPink.LevelReturnKernel

/-!
# Reaching separated curve centers in a prescribed open region

The initial points may have arbitrarily small or large arithmetic
cost. If their cost does not have a subpower bound, every equation
of the original low locus also persists on the fine sheet.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Precision Locus Separation Metric SheetReturns DiskMoments DiskMoments.FieldCover RealSampling

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → Vec (n+1)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))}

def Accessible (N : MaximalSystem I u y) (a : ℕ) (Q : Finset (JetRing ((n+1)+(n+1)))) (c : ℕ) :
    Set (Vec (n+1)) :=
  {v | JoinedIn (G.planeModel.F.affine ∩ Locus.positive Q) (y a) v ∧
    closedBall v (Real.exp (-(c:ℝ))) ⊆ Locus.positive Q ∧ (¬ Small I u y → v ∈ PrimeChart.locus (N.prime a))}

include hG hx in
theorem exists_curve_centers (N : MaximalSystem I u y) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ G.planeModel.F.affine ∩ Locus.positive (Q a)) :
    ∃ (z : ℕ → Vec (n+1)) (T : MaximalSystem I u z) (c : ℕ → ℕ),
      (∀ k, Moderate I u 0 (fun a => z a k)) ∧ Gap I u 0 z ∧ ¬ Small I u z ∧ Subpower I c u ∧
      (∀ᶠ a in (I : Filter ℕ), z a ∈ G.planeModel.F.affine) ∧
      ∀ κ > (0:ℝ), ∀ᶠ a in (I : Filter ℕ), ∀ (j : Fin (dimension T.s) ↪ Fin (n+1)) (F : T.FineSheet a j (fineRadius u κ a)),
        MapsTo F.lift (ball (z a ∘ j) (fineRadius u κ a)) (Accessible (G:=G) N a (Q a) (c a)) := by
  let U := fun a => G.planeModel.F.affine ∩ Locus.positive (Q a)
  obtain ⟨v,B,hn,hb,hp⟩ : ∃ (v : ℕ → Vec (n+1)) (B : MaximalSystem I u v), ¬ Small I u v ∧
      (∀ᶠ a in (I : Filter ℕ), JoinedIn (U a) (y a) (v a)) ∧ (¬ Small I u y → B.prime = N.prime) := by
    by_cases hs : Small I u y
    · have h (a) : ∃ v, y a ∈ U a → JoinedIn (U a) (y a) v ∧ ¬ IsAlgebraic ℚ (v 0) := by
        by_cases ha : y a ∈ U a
        · obtain ⟨v,hv⟩ := G.planeModel.joined_transcendental (isOpen_positive _) ha
          exact ⟨v,fun _ => hv⟩
        exact ⟨0,fun h => (ha h).elim⟩
      choose v hv using h
      obtain ⟨B⟩ := exists_maximalSystem hu v
      refine ⟨v,B,?_,hy.mono (fun a ha => (hv a ha).1),fun h => (h hs).elim⟩
      rintro ⟨b,_,hh⟩
      obtain ⟨a,ha,J,hJ,_,hh,_⟩ := (hy.and hh).exists
      letI := hJ
      exact (hv a ha).2 ((Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,hh 0⟩:J)).algHom J.val)
    exact ⟨y,N,hs,hy.mono fun _ h => JoinedIn.refl h,fun _ => rfl⟩
  obtain ⟨_,_,h⟩ := hG.exists_level_kernel hx
  obtain ⟨K,_⟩ := h Unit 1 continuous_const
  obtain ⟨f,z,T,c,hz,_,ht,hc,hm,h⟩ := B.exists_fine_region K.arithmetic_base hu hQ (hb.mono fun _ h => h.target_mem)
  refine ⟨z,T,c,hz.moderate,hz.gap,mt ht hn,hc,hm.mono (fun _ h => h.1),fun κ hk => ?_⟩
  filter_upwards [hb,hm,h κ hk] with a hb hm h j F t ht
  obtain ⟨h₁,h₂⟩ := h j F ht
  refine ⟨hb.trans (h₁.mono hm.2),fun s hs p hp => h₂ hs _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)),?_⟩
  intro hs
  rw [← hp hs]
  exact h₁.target_mem.2

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
