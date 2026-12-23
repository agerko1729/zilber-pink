import ZilberPink.BKUTransferTangent
import ZilberPink.BKUMatchInitial
import ZilberPink.BKUSupportRigid

/-!
# Initial data at a mark where the common summand moves
-/

/-!
## Two filtered maps in adapted de Rham frames
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open AffineLine PlaneVariation DiskFlow Retract
variable {V : Variation (model P) r} {W : Variation (model Q) n}
    {U : Realization V A} {Z : Realization W B} {x : Space P} {y : Space Q}
    {i : Fin n} {j : Fin r} {g : ℂ → ℂ} {L : Rect n r} {R : Rect r n}
    (hu : FlatForm.Adapted U (fun _ => 1)) (hz : FlatForm.Adapted Z (fun _ => 1))

theorem normalize {a : Fin r → ℤ} {b : Fin n → ℤ} (M : Mat r) (N : Mat n) (hn : N.det ≠ 0)
    (h : ∀ p, L.mulVec '' step a (M⁻¹ * 1) p ⊆ step b (N⁻¹ * 1) p) : Respects a b (N * L * M⁻¹) := by
  apply respects_iff.mpr
  rintro p _ ⟨v,hv,rfl⟩
  have hm : (M⁻¹).mulVec v ∈ step a (M⁻¹ * 1) p := by
    rw [show step a (M⁻¹ * 1) p = (M⁻¹).mulVec '' step a 1 p from columnSpace_mul ..]
    exact ⟨v,hv,rfl⟩
  have hh := h p ⟨_,hm,rfl⟩
  rw [show step b (N⁻¹ * 1) p = (N⁻¹).mulVec '' step b 1 p from columnSpace_mul ..] at hh
  obtain ⟨w,hw,he⟩ := hh
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,←he,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]
  exact hw

include hu hz in
theorem transfer_frames (hg : AnalyticAt ℂ g (coord y)) (he : g (coord y) = coord x)
    (hh : ∀ᶠ t in 𝓝 (coord y), ∀ p : ℤ,
      (L.mulVec '' step V.label (V.H x (line P (g t))) p ⊆ step W.label (W.H y (line Q t)) p) ∧
      (R.mulVec '' step W.label (W.H y (line Q t)) p ⊆ step V.label (V.H x (line P (g t))) p)) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = coord x ∧ ∀ᶠ t in 𝓝 0,
      Respects V.label W.label (frame (U.C x) (Z.C y) (u t) (coord y+t) L) ∧
      Respects W.label V.label (frame (Z.C y) (U.C x) (coord y+t) (u t) R) := by
  let u := fun t => g (coord y+t)
  have ha : AnalyticAt ℂ u 0 := hg.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have ht : Tendsto (fun t : ℂ => coord y+t) (𝓝 0) (𝓝 (coord y)) := by
    simpa only [add_zero] using ((hasDerivAt_id' 0).const_add (coord y)).continuousAt.tendsto
  refine ⟨u,ha,by simp only [u,add_zero,he],?_⟩
  have hk : Tendsto g (𝓝 (coord y)) (𝓝 (coord x)) := he ▸ hg.continuousAt.tendsto
  refine ht.eventually (p:=fun t => Respects V.label W.label (frame (U.C x) (Z.C y) (g t) t L) ∧
    Respects W.label V.label (frame (Z.C y) (U.C x) t (g t) R)) ?_
  filter_upwards [hk.eventually (hu.flat_steps x),hz.flat_steps y,hh,hk.eventually (U.equation_near x),
    Z.equation_near y] with t h₁ h₂ h' hU hZ
  simp only [←h₁.2,←h₂.2,FlatForm.flat] at h'
  exact ⟨normalize _ _ hZ.1 (fun p => (h' p).1),normalize _ _ hU.1 (fun p => (h' p).2)⟩

end
end ZilberPink.CurveMatch

/-! ## Choosing the initial mark -/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open AffineLine PlaneVariation DiskFlow Retract
variable {V : Variation (model P) r} {W : Variation (model Q) n}
    {U : Realization V A} {Z : Realization W B} {x : Space P} {y : Space Q}
    {i : Fin n} {j : Fin r} {g : ℂ → ℂ} {L : Rect n r} {R : Rect r n}
    (hu : FlatForm.Adapted U (fun _ => 1)) (hz : FlatForm.Adapted Z (fun _ => 1))

def MovingSupport (Z : Realization W B) (y : Space Q) (L : Rect n r) (R : Rect r n) : Prop :=
  (L*R)*(L*R) = L*R ∧ (∀ T ∈ W.genericGroup y, Commute (L*R) T) ∧
    2 ≤ CurveSymmetry.supportRank W y (L*R) ∧
    Z.conjugation y (L*R) (coord y) * B (coord y) * Z.conjugation y (L*R) (coord y) ∉ parabolicSpace W.label 1

def supported (U : Realization V A) (Z : Realization W B) (i : Fin n) (j : Fin r) : Set (Index r n → ℂ) :=
  {w | ∃ (x : Space P) (y : Space Q) (u : ℂ → ℂ) (L : Rect n r) (R : Rect r n),
    let T := frame (U.C x) (Z.C y) (coord x) (coord y) L
    w = state (coord x) (coord y) T ∧ AnalyticAt ℂ u 0 ∧ u 0 = coord x ∧
    (∀ᶠ t in 𝓝 0, Respects V.label W.label (frame (U.C x) (Z.C y) (u t) (coord y+t) L) ∧
      Respects W.label V.label (frame (Z.C y) (U.C x) (coord y+t) (u t) R)) ∧
    (T * A (coord x)) i j ≠ 0 ∧ (B (coord y) * T) i j ≠ 0 ∧ MovingSupport Z y L R}

theorem supported_subset (hij : W.label i < V.label j) :
    supported U Z i j ⊆ states P Q A B V.label W.label i j := by
  rintro w ⟨x,y,g,L,R,heq,hg,he,hh,hp,_,_⟩
  let T := fun t => frame (U.C x) (Z.C y) (g t) (coord y+t) L
  have ha : AnalyticAt ℂ T 0 :=
    frame_analytic hg (analyticAt_const.add analyticAt_id) analyticAt_const
      (he.symm ▸ FlatForm.analytic_frame U x) (by simpa using FlatForm.analytic_frame Z y)
      (he.symm ▸ U.det x)
  have hU : ∀ᶠ t in 𝓝 (g 0), Fundamental A (U.C x) t := by rw [he];exact U.equation_near x
  let H : Segment P Q A B i j := ⟨coord y,g,T,hg,ha,he.symm ▸ coord_notMem x,coord_notMem y,
    by simpa only [T,he,add_zero] using hp,hh.mono (fun _ h => h.1 i j hij),
    frame_ode (T:=L) hg hU (Z.equation_near y)⟩
  exact ⟨H,by simp only [H,Segment.run,T,he,add_zero,heq],hh.mono fun _ h => h.1⟩

include hu hz in
theorem transfer_pivot (hg : AnalyticAt ℂ g (coord y)) (he : g (coord y) = coord x)
    (hh : ∀ᶠ t in 𝓝 (coord y), ∀ p : ℤ,
      (L.mulVec '' step V.label (V.H x (line P (g t))) p ⊆ step W.label (W.H y (line Q t)) p) ∧
      (R.mulVec '' step W.label (W.H y (line Q t)) p ⊆ step V.label (V.H x (line P (g t))) p)) (hM : MovingSupport Z y L R) :
    ∃ (i : Fin n) (j : Fin r) (M : Rect n r), W.label i < V.label j ∧
      state (coord x) (coord y) M ∈ supported U Z i j := by
  obtain ⟨f,hf,he',ht⟩ := transfer_frames hu hz hg he hh
  let X := frame (U.C x) (Z.C y) (coord x) (coord y) L
  let J := frame (Z.C y) (U.C x) (coord y) (coord x) R
  have hX : Respects V.label W.label X ∧ Respects W.label V.label J := by
    simpa only [he',add_zero] using ht.self_of_nhds
  have heq : X*J = Z.conjugation y (L*R) (coord y) := frame_comp L R (U.det x)
  have hN : ¬ Respects V.label W.label (B (coord y) * X) := by
    intro h
    have hk := ((hX.1.comp hX.2).comp (h.comp hX.2)).parabolic
    rw [Matrix.mul_assoc (B (coord y)) X J,heq,←mul_assoc] at hk
    exact hM.2.2.2 hk
  unfold Respects at hN
  push Not at hN
  obtain ⟨i,j,hij,hn⟩ := hN
  have hU : ∀ᶠ t in 𝓝 (f 0), Fundamental A (U.C x) t := by rw [he'];exact U.equation_near x
  have hode := frame_ode (T:=L) hf hU (Z.equation_near y)
  have hs := respects_derivative hode.self_of_nhds (ht.mono fun _ h => h.1) i j hij
  simp only [he',add_zero] at hs
  change (B (coord y) * X) i j - deriv f 0 * (X * A (coord x)) i j = 0 at hs
  have hp : (X * A (coord x)) i j ≠ 0 := fun h => hn (by simpa only [h,mul_zero,sub_zero] using hs)
  exact ⟨i,j,X,hij,x,y,f,L,R,rfl,hf,he',ht,hp,hn,hM⟩

end
end ZilberPink.CurveMatch
