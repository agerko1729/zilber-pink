import ZilberPink.FlagRankClosure
import ZilberPink.FrameTensorClosure
import ZilberPink.CountableFrameClosures

/-!
# Differential rank at a polarized point of an orbit closure

Regular tensor coordinates and rank minors preserve two conditions
on the Zariski closure of a reference set of invertible frames.
At the center, a polarized splitting and the reality of the
detector upgrade the filtration condition to pure weight zero.
Local elimination then gives the differential bound.

The orbit reference sets include every frame of each translated
flag, so no single representative of the flag is prescribed.
-/

namespace ZilberPink.Coordinates

open Filter Tensor
open scoped Topology

variable {r d : ℕ} {a : Fin r → ℤ} {w k : ℤ} {F : Vec d → Mat r}
    {H B : Mat r} {Q Q' : Matrix (Fin r) (Fin r) ℚ} {G S : Set (Mat r)}

/-- The central splitting need not be a splitting for the reference
group. The detector is integral and therefore real. -/
theorem Tensor.LineDetector.rank_le_on_closure (D : LineDetector G) (hG : RationalGroup G)
    (hS : ∀ A ∈ S, A.det ≠ 0)
    (hv : ∀ A ∈ S, ∀ s, weight w a s < 0 → (rho D.m D.k A⁻¹).mulVec D.v s = 0)
    (hr : ∀ A ∈ S, Filtered.rank (parabolicSpace a A) (lieSpace hG) ≤ k)
    (hH : Polarized w a Q H) (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (he : ∀ p, step a (F 0) p = step a H p) (hc : ∀ᶠ t in 𝓝 0, F t ∈ frameClosure S) :
    Filtered.rank (parabolicSpace a H) (frameDerivative F).range ≤ k := by
  have h₀ := hc.self_of_nhds
  have ht := hc.mono fun _ h => vanishing_below_on_closure hS hv h
  have hp := (weight_zero_iff_filtered hH D.integral.real h₀.1 he).mpr ht.self_of_nhds
  refine (D.rank_frameDerivative_le hG hH.basis hF h₀.1 he hp ht).trans ?_
  rw [← parabolicSpace_eq_of_step_eq he]
  exact filtered_rank_le_on_closure a (lieSpace hG) hS hr h₀

/-- All invertible frames of flags in the orbit of the reference. -/
def orbitFrames (a : Fin r → ℤ) (G : Set (Mat r)) (B : Mat r) : Set (Mat r) :=
  {A | A.det ≠ 0 ∧ ∃ T ∈ G, ∀ p, step a A p = step a (T * B) p}

private theorem step_mul_image (X Y : Mat r) (p : ℤ) :
    step a (X * Y) p = X.mulVec '' step a Y p := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, Matrix.mulVec_mulVec ..⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (Matrix.mulVec_mulVec ..).symm⟩

private theorem regular_eval_mul (K : Mat r) (p : MvPolynomial (Fin r × Fin r) ℂ) :
    FrameRegular (fun T : Mat r => MvPolynomial.eval (fun ij => (T * K) ij.1 ij.2) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact FrameRegular.const c
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p ij hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply hp.mul
    simp only [Matrix.mul_apply]
    exact FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.entry ij.1 l).mul (FrameRegular.const (K l ij.2))

/-- Closure of the orbit in the frame model still depends only
on the filtration represented by an invertible frame. -/
theorem mem_orbitClosure_of_step_eq {X Y : Mat r}
    (hx : X ∈ frameClosure (orbitFrames a G B)) (hy : Y.det ≠ 0)
    (he : ∀ p, step a Y p = step a X p) : Y ∈ frameClosure (orbitFrames a G B) := by
  let K := X⁻¹ * Y
  have hu := isUnit_iff_ne_zero.mpr hx.1
  have hxy : X * K = Y := Matrix.mul_nonsing_inv_cancel_left _ _ hu
  have hd : K.det ≠ 0 := by
    intro hn
    apply hy
    rw [← hxy, Matrix.det_mul, hn, mul_zero]
  have hm (T : Mat r) (ht : T ∈ orbitFrames a G B) : T * K ∈ orbitFrames a G B := by
    obtain ⟨hT, A, hg, hf⟩ := ht
    refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hT hd, A, hg, fun p => ?_⟩
    unfold K
    rw [← mul_assoc, step_mul_image, he, ← step_mul_image,
      Matrix.nonsing_inv_mul_cancel_right _ _ hu, hf]
  refine ⟨hy, fun p hp => ?_⟩
  rw [← hxy]
  exact (regular_eval_mul K p).zero_of_mem_closure (fun _ h => h.1) (fun T h => hp _ (hm T h)) hx

theorem Tensor.LineDetector.filtered_on_orbitFrames (D : LineDetector G) (hG : RationalGroup G)
    (hB : Polarized w a Q' B) (hT : hodgeTorus w a B ⊆ G) {A : Mat r}
    (ha : A ∈ orbitFrames a G B) :
    ∀ s, weight w a s < 0 → (rho D.m D.k A⁻¹).mulVec D.v s = 0 := by
  obtain ⟨hA, T, ht, he⟩ := ha
  have hd : (T * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero (hG.det_ne ht) hB.basis
  have hv := D.balanced_mul hG ht (D.balanced_of_torus hB hT)
  exact vanishing_below_of_step_le hd hA (fun p => (he p).ge) (fun s hs => hv s hs.ne)

theorem RationalGroup.rank_eq_on_orbitFrames (hG : RationalGroup G) (hB : B.det ≠ 0)
    {A : Mat r} (ha : A ∈ orbitFrames a G B) :
    Filtered.rank (parabolicSpace a A) (lieSpace hG) =
      Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  obtain ⟨_, T, ht, he⟩ := ha
  rw [parabolicSpace_eq_of_step_eq he, hG.rank_mul a hB ht]

theorem rank_frameDerivative_le_of_orbitClosure (hG : RationalGroup G)
    (hB : Polarized w a Q' B) (hT : hodgeTorus w a B ⊆ G)
    (hH : Polarized w a Q H) (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (he : ∀ p, step a (F 0) p = step a H p)
    (hc : ∀ᶠ t in 𝓝 0, F t ∈ frameClosure (orbitFrames a G B)) :
    Filtered.rank (parabolicSpace a H) (frameDerivative F).range ≤
      Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  obtain ⟨D⟩ := exists_lineDetector hG
  exact D.rank_le_on_closure hG (fun _ h => h.1) (fun _ h => D.filtered_on_orbitFrames hG hB hT h)
    (fun _ h => (hG.rank_eq_on_orbitFrames hB.basis h).le) hH hF he hc

variable {I : Type} [Countable I]

theorem exists_orbitClosure_rank_bound {G : I → Set (Mat r)} {B : I → Mat r}
    {Q' : I → Matrix (Fin r) (Fin r) ℚ} (hG : ∀ i, RationalGroup (G i))
    (hB : ∀ i, Polarized w a (Q' i) (B i)) (hT : ∀ i, hodgeTorus w a (B i) ⊆ G i)
    (hH : Polarized w a Q H) (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (he : ∀ p, step a (F 0) p = step a H p)
    (hc : ∀ᶠ t in 𝓝 0, ∃ i, F t ∈ frameClosure (orbitFrames a (G i) (B i))) :
    ∃ i, Filtered.rank (parabolicSpace a H) (frameDerivative F).range ≤
      Filtered.rank (parabolicSpace a (B i)) (lieSpace (hG i)) := by
  obtain ⟨i, hi⟩ := exists_eventually_mem_frameClosure hF hc
  exact ⟨i, rank_frameDerivative_le_of_orbitClosure (hG i) (hB i) (hT i) hH hF he hi⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n s : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X}
    {i x : X} {S : Vec s → Mat r} {p : Vec d → Vec s} {Ψ : Vec d → Mat r}

/-- The flag inequality for a moving frame germ in countably many
Zariski closures of marked source orbits. -/
theorem flag_bound_of_orbitClosures (j y : I → X)
    (hy : ∀ l, y l ∈ V.patch (j l)) (hz : ∀ l, y l ∈ (Z : Set X)) (hx : x ∈ V.patch i)
    (hS : ∀ l k, AnalyticAt ℂ (fun t => S t l k) 0)
    (he : ∀ q, step V.label (S 0) q = step V.label (V.H i x) q)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0)
    (hΨ : ∀ l k, AnalyticAt ℂ (fun t => Ψ t l k) 0) (hΨ₀ : Ψ 0 = 1)
    (hc : ∀ᶠ t in 𝓝 0, ∃ l, (Ψ t)⁻¹ * S (p t) ∈
      frameClosure (orbitFrames V.label (V.markedGroup (j l) (y l)) (V.H (j l) (y l)))) :
    Filtered.rank (parabolicSpace V.label (V.H i x))
      (frameDerivative (fun t => (Ψ t)⁻¹ * S (p t))).range ≤ V.data.a Z := by
  let F := fun t => (Ψ t)⁻¹ * S (p t)
  have hF : ∀ l k, AnalyticAt ℂ (fun t => F t l k) 0 :=
    analytic_mul_frame (analytic_inverse_frame hΨ (by simp [hΨ₀]))
      (fun l k => (hS l k).comp_of_eq hp hp₀)
  have he' : ∀ q, step V.label (F 0) q = step V.label (V.H i x) q := by
    simpa only [F, hp₀, hΨ₀, inv_one, one_mul] using he
  obtain ⟨l, h⟩ := exists_orbitClosure_rank_bound (fun l => V.markedGroup_rational (hy l))
    (fun l => V.polarized (j l) (y l) (hy l)) (fun _ => torus_le_pointGroup _ _ _)
    (V.polarized i x hx) hF he' hc
  have hy' := (V.domain_isGreatest Z).2 ⟨y l, hz l, rfl⟩
  rw [V.chart_orbitRank (hy l)] at hy'
  exact h.trans hy'

end Variation
end ZilberPink.Coordinates
