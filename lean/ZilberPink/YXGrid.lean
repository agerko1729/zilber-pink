import ZilberPink.YHFit
import ZilberPink.YDAvoiding

/-!
# Local averages above every ordinary point

The same radius is used on all sheets above a point.
The radius is one hundredth of the distance to the
nearest puncture.
-/

namespace ZilberPink.Energy.Hermitian.FlatMetric

open Metric Set MeasureTheory

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} (M : FlatMetric X ρ)

noncomputable def diskAt (P : Finset ℂ) (z : ℂ) : Disk := Disk.avoiding P (1 / 100) z

structure Grid (P : Finset ℂ) where
  lift : ∀ p, DiskLift X.proj (diskAt P (X.z p))
  center : ∀ p, (lift p).lift (X.z p) = p
  chart : Ω → Chart r
  fits : ∀ p, M.Fits (lift p) (chart p)

theorem exists_grid {P : Finset ℂ} (hp : P.Nonempty) (he : X.base = (P : Set ℂ)ᶜ) :
    Nonempty (Grid M P) := by
  have h (p : Ω) : ∃ L : DiskLift X.proj (diskAt P (X.z p)), L.lift (X.z p) = p := by
    have hu : X.z p ∈ (P : Set ℂ)ᶜ := he ▸ (X.proj p).property
    have hh := (P.finite_toSet.isClosed.notMem_iff_infDist_pos hp).mp hu
    have hs : (diskAt P (X.z p)).region ⊆ X.base :=
      he.symm ▸ Disk.avoiding_region (by norm_num : (1 / 100 : ℝ) ∈ Ioo 0 1) hh
    exact exists_diskLift X.cover hs rfl
  choose L hc using h
  choose Q hQ using fun p => M.exists_chart (L p)
  exact ⟨⟨L, hc, Q, hQ⟩⟩

namespace Grid

variable {M} {P : Finset ℂ} (A : M.Grid P)

theorem closes (p : Ω) (a : F) : (A.chart p).Closes (A.chart (X.deck a p)) (ρ a) := by
  have he : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
  refine (A.fits p).closes (A.fits (X.deck a p)) (congrArg (diskAt P) he) ?_
  exact (A.center _).trans (congrArg (X.deck a) (A.center p)).symm

theorem compare {D : Disk} {L : DiskLift X.proj D} {Q : Chart r} (h : M.Fits L Q)
    {p : Ω} (hd : D = diskAt P (X.z p)) (hc : L.lift D.center = p) (v : Vec r) :
    Q.mean v = (A.chart p).mean v := by
  rw [((A.fits p).starts h hd (hc.trans (A.center p).symm)).mean_eq, Matrix.one_mulVec]

end Grid
end ZilberPink.Energy.Hermitian.FlatMetric
