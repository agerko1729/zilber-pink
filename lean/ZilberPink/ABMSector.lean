import ZilberPink.ABMScalar
import ZilberPink.ABMMetric
import ZilberPink.ZNMaximum

/-!
# Lifted families of holomorphic sectors

The transverse parameters vary continuously. Holomorphicity
is only needed along the individual half-plane coordinates.
-/

namespace ZilberPink.Coordinates

open Set HalfplaneProduct PathCover FixedPart
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {K : Type*} [TopologicalSpace K] {k : ℕ} {x : X}

theorem HalfplaneProduct.isOpen_upper (k : ℕ) : IsOpen (upper k) := by
  unfold upper
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply i))

structure HolomorphicSector (M : ProjectiveModel X n) (x : X)
    (K : Type*) [TopologicalSpace K] (k : ℕ) where
  lift : K × Vec k → Total (M.point x)
  continuous : ContinuousOn lift (univ ×ˢ upper k)
  curve : ∀ p z, z ∈ upper k → ∀ i t, 0 < t.im →
    M.HolomorphicCurveAt (fun s => M.value (lift (p,Function.update z i s)).proj) t

theorem HolomorphicSector.continuous_slice (S : HolomorphicSector M x K k)
    (p : K) {z : Vec k} (hz : z ∈ upper k) (i : Fin k) {t : ℂ} (ht : 0 < t.im) :
    ContinuousAt (fun s => S.lift (p,Function.update z i s)) t := by
  have h : Continuous (fun s : ℂ => (p,Function.update z i s)) := by fun_prop
  have hc := S.continuous.continuousAt
    ((isOpen_univ.prod (isOpen_upper k)).mem_nhds
      (show (p,Function.update z i t) ∈ univ ×ˢ upper k from ⟨mem_univ _,update_upper hz i ht⟩))
  exact hc.comp_of_eq h.continuousAt rfl

namespace Variation

variable (V : Variation M r)

theorem coverPotential_path (D : Pencil V.weight V.label) (v : Vec r)
    {y : X} (γ : Path (M.point y) (M.point x)) :
    V.coverPotential D (.refl _) v ⟨M.point y,.mk γ.symm⟩ =
      D.potential (V.Q x) (V.transportedFrame γ).val v := by
  change D.potential (V.Q y) (V.H y y) ((V.transportChange γ.symm).l.mulVec v) =
    V.transportPotential D γ v
  rw [transportPotential_eq,transportChange_symm]
  rfl

theorem sector_total [IrreducibleSpace X] (hs : M.Smooth) [CompactSpace K]
    (S : HolomorphicSector M x K k) {D : Pencil V.weight V.label} (hD : D.Good)
    {v : Vec r} (hv : star v = v) (hn : v ≠ 0) :
    ∃ C N : ℕ, ∀ (p : K) (z : Vec k), (∀ i, 1 ≤ (z i).im) →
      ∀ (y : X) (γ : Path (M.point y) (M.point x)), S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ →
        D.total (V.Q x) (V.transportedFrame γ).val v ≤ (C:ℝ) * (1+‖z‖)^N := by
  let u := V.coverPotential D (Homeomorph.refl M.Points) (z := M.point x) v
  have hc : ContinuousOn (u ∘ S.lift) (univ ×ˢ anchors k) :=
    (V.continuous_coverPotential _ hD hv hn hs).comp_continuousOn
      (S.continuous.mono (fun _ h => ⟨h.1,anchors_upper h.2⟩))
  obtain ⟨c,hc',hh⟩ := family_bound (u := fun p z => u (S.lift (p,z))) hc
    (fun _ _ _ => V.coverPotential_neg _ hD hv hn _)
    (fun p z hz i t ht => V.cover_curve_comparison hD hv hn _
      (S.continuous_slice p hz i ht) (S.curve p z hz i t ht))
  obtain ⟨C,N,h⟩ := power_bound D.e_pos hc' k
  refine ⟨C,N,fun p z hz y γ he => ?_⟩
  have hpos := (hD _ _ (V.polarized_transportedFrame γ) _ hv hn).1
  apply h _ _ (le_add_of_nonneg_right (norm_nonneg _)) hpos
  have hl := hh p z hz
  dsimp only [u] at hl
  rw [he,V.coverPotential_path] at hl
  exact hl

end Variation
end
end ZilberPink.Coordinates
