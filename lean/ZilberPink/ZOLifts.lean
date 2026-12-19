import ZilberPink.ZOUnique
import ZilberPink.ZOGermGroup
import ZilberPink.ZOLocal
import ZilberPink.Curve

/-!
# Comparing the original and displaced base germs

In the finite-precision comparison the original sample
determines the arithmetic enlargement. The graph center,
which may have moved off the original subvariety, computes
the same component. Lie inclusion at this center gives the
required lifts modulo the flag stabilizer.
-/

namespace ZilberPink.Coordinates

open Filter Precision MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r m d : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {j : Fin n} {y : ℕ → X} {z : ℕ → Vec m}

namespace ProjectiveModel

def pointsOf (M : ProjectiveModel X n) (y : ℕ → X) (a : ℕ) : Subvariety X :=
  letI := M.t1
  ZilberPink.point (y a)

theorem baseSamples_of_gap (i : Fin n ↪ Fin m) (hg : Gap L u g z)
    (hc : ∀ᶠ a in (L : Filter ℕ), M.rep (y a) j ≠ 0 ∧ M.chart j (y a) = z a ∘ i) :
    M.BaseSamples L u g j (M.pointsOf y) y := by
  refine ⟨hc.mono (fun _ h => ⟨Set.mem_singleton _,h.1⟩),?_⟩
  intro f hf hn
  have he : (fun a => eval (M.chart j (y a)) (f a)) =ᶠ[(L : Filter ℕ)]
      fun a => eval (z a) (rename i (f a)) := by
    filter_upwards [hc] with a ha
    rw [ha.2,eval_rename]
  have hv := hg _ (hf.rename i) (hn.congr he)
  filter_upwards [he,hv] with a ha hh w hw _
  rw [show w = y a from hw,ha,hh]

end ProjectiveModel

namespace Variation.FrameChart

variable [IrreducibleSpace X] {V : Variation M r}
    {x : Vec m} (F : V.FrameChart x) {Y : Subvariety X}

/-- Inclusion in the image of the discrepancy differential on
the tangent space cut out by the indicated rows. -/
def GermLieBound (s : Finset (Fin m)) (p : Separation.PolyField m) (Y : Subvariety X) : Prop :=
  ∀ T ∈ lie (V.germGroup Y F.i (F.base 0)), ∃ v,
    (Locus.atPoint p x).mulVec v ∈ Locus.free s ∧ derivativeAt F.θ x v = T

theorem affineLifts_of_germLieBound (hs : M.Smooth) (P : M.LocalPlot (Y : Set X) (F.base 0) d)
    {s : Finset (Fin m)} {p : Separation.PolyField m} (hl : F.GermLieBound s p Y) :
    F.AffineLifts s p Y := by
  obtain ⟨y,hy,hi,he,h,_,_,hr⟩ := V.germGroup_maximal hs P F.mem
  refine ⟨y,hy,hi,(h.self (P.center ▸ P.lands.self_of_nhds)).2,hr,fun T hT => ?_⟩
  obtain ⟨w,hw,hT'⟩ := hl T (he.symm ▸ (show T ∈ lie (V.markedGroup F.i y) from hT))
  exact ⟨w,hw,by rw [hT',sub_self]; exact Submodule.zero_mem _⟩

variable {Z : ℕ → Subvariety X} (i : Fin n ↪ Fin m) (F : ∀ a, V.FrameChart (z a))

theorem eventually_affineLifts (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (B : ProjectiveModel.BaseLocus (M := M) L u j Z y) (h : M.BaseSamples L u g j Z y)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hg : Gap L u g z)
    (hm : ∀ k, Moderate L u g (fun a => M.chart j (y a) k))
    (ht : ∀ k, Negligible L u g (fun a => M.chart j (y a) k - z a (i k)))
    (hc : ∀ᶠ a in (L : Filter ℕ), M.rep ((F a).base 0) j ≠ 0 ∧ M.chart j ((F a).base 0) = z a ∘ i)
    (N : Locus.MaximalSystem L u z)
    (hl : ∀ᶠ a in (L : Filter ℕ), (F a).GermLieBound N.s (N.p a) (B.Y a)) :
    ∀ᶠ a in (L : Filter ℕ), (F a).AffineLifts N.s (N.p a) (B.Y a) := by
  let w := fun a => (F a).base 0
  have hw := ProjectiveModel.baseSamples_of_gap (y := w) i hg hc
  obtain ⟨C⟩ := hw.exists_locus hu.2
  have he (k) : Negligible L u g (fun a => M.chart j (y a) k - M.chart j (w a) k) := by
    apply (ht k).congr
    filter_upwards [hc] with a ha
    exact congrArg (M.chart j (y a) k - ·) (congrFun ha.2 k).symm
  filter_upwards [B.eq_of_residue C h hw hu hM hm he,C.immersedPlot hw hu.2 hM,hl] with a he hP hl
  rw [← he] at hP
  obtain ⟨P⟩ := hP
  exact (F a).affineLifts_of_germLieBound hs P.toLocalPlot hl

end Variation.FrameChart
end
end ZilberPink.Coordinates
