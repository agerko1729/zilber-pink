import ZilberPink.AARFormula
import ZilberPink.AARHeight
import ZilberPink.AAURational
import ZilberPink.ZLInput

/-!
# Affine comparison from a single arithmetic patch

Start at separated base centers converging inside the patch.
Only the sampled centers require a displaced comparison, on
the original graph. The frame formula, flag tests, projection,
linear kernel test and lifts are conclusions.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {D} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {Z : ℕ → Subvariety X}
    {A : Matrix (Fin (r*r)) (Fin (n+r*r)) (JetRing (n+r*r))}

namespace ShiftedData

variable (e : D.ShiftedData I u g y Z A)

theorem gap_coords (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) : Gap I u g e.coords := by
  let i : Fin ν ↪ Fin (ν+r*r) := Fin.castAddEmb (r*r)
  have hg : Gap I u g (fun a => e.coords a ∘ i) := by
    rw [show (fun a => e.coords a ∘ i) = e.z from funext e.coords_proj]
    exact e.gap
  obtain ⟨C,B,hC,hB,h,_⟩ := e.coord_ratios
  apply hg.rational_lift hu (fun k => Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp e.coords_limit k))
    C B hC hB
  filter_upwards [h] with a ha
  rw [show e.coords a ∘ i = e.z a from e.coords_proj a]
  exact ha

end ShiftedData

variable (D) {h : ℝ} {b : ℕ → X}

theorem exists_affineInput_of_samples (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop) (hg : h < g) (hc : ((5*(2+(ν+r*r)) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x))) (hb : M.BaseSamples I u h L.j Z b)
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a)
    (hl : ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
      M.BaseSamples I u g L.j Z y →
      (∀ᶠ a in (I : Filter ℕ), Nonempty (M.ImmersedPlot (Z a) (y a) (Order.height (Z a)).toNat)) →
      D.HasDisplacedLie I u g y) :
    Nonempty (V.AffineInput I u g Z) := by
  have hu' : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop := ⟨hu.1.trans hg.le,hu.2⟩
  have hdim : ∀ᶠ a in (I : Filter ℕ), ∃ k : Fin (n+1), (Order.height (Z a)).toNat = k.val :=
    .of_forall fun a => ⟨⟨_,Nat.lt_succ_of_le (ENat.toNat_le_of_le_coe (M.height_lt_ambient (Z a)).le)⟩,rfl⟩
  obtain ⟨k,hd⟩ := Ultrafilter.eventually_exists_iff.mp hdim
  obtain ⟨y,W,Q,A,hy,hb,hs',hA,hker,hv⟩ := D.exists_flag_samples hs hu hg hc ht hb hd
  have hplot := hv.mono fun _ h => h.2.2
  have hl' := hl y hy hb ((hd.and hplot).mono fun _ h => h.1.symm ▸ h.2)
  obtain ⟨e⟩ := D.exists_shiftedData hs hM hu' hy hb hker hl'
  obtain ⟨H,hH,hf⟩ := D.exists_marked_frames hs hy hplot hh
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu.2 e.coords
  have he := e.gap_coords hu'
  exact ⟨{
    k := k.val, dim := hd, m := ν+r*r, b := r*r, s := n,
    x := D.flagGraph ∘ y, z := e.coords, v := W, sample := hs', close := e.coords_close hu' hy, gap := he,
    j := L.j, idx := flagIndices n r, y := y, base := hb, coords := .of_forall fun a => (D.flagGraph_coords (y a)).symm,
    B := e.B, N := N, P := fun _ => flagProjection n r, Q := fun _ => Q,
    projection := fun _ _ => moderate_const hu' _, inverse := fun _ _ => moderate_const hu' _,
    left := hv.mono fun _ h => h.2.1, A := fun _ => flagRows A, low := hA, horizontal := hv.mono fun _ h => h.1,
    F := e.chart, recovers := e.chart_recovers, lifts := e.chart_lifts N hu.2, rows := e.chart_rows N hu.2,
    R := fun _ => V.Q D.i, H := H, polarized := hH, height := hf.mono fun _ h => h.1, rank := hf.mono fun _ h => h.2.1,
    S := flagVariables n r, flag := hf.mono fun _ h => h.2.2, formula := e.chart_formula N hu' hM hy hb he }⟩

theorem exists_affineInput (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop) (hg : h < g) (hc : ((5*(2+(ν+r*r)) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x))) (hb : M.BaseSamples I u h L.j Z b)
    (hh : ∀ C : ℕ, ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ u a)
    (hl : ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) → D.HasDisplacedLie I u g y) :
    Nonempty (V.AffineInput I u g Z) :=
  D.exists_affineInput_of_samples hs hM hu hg hc ht hb hh (fun y hy _ _ => hl y hy)

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
