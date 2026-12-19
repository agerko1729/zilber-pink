import ZilberPink.MovingSamplesRows
import ZilberPink.PointMotionEscape

/-!
# Sector jet data on moving holomorphic graphs

Rows are polynomial in the graph coordinates. The flag
polynomials and the choice of separated representative are
retained so that actual comparison germs can be tested there.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

structure WindowGraph (V : Variation M r) (W : M.SampleWindow I u κ j Z b) where
  m : ℕ
  l : ℕ
  e : ℕ
  G : ℕ → Vec W.dim → Vec m
  idx : Fin n ↪ Fin m
  A : ℕ → Matrix (Fin l) (Fin m) (JetRing m)
  low : LowMatrix I u A
  S : Fin r × Fin r → MvPolynomial (Fin m) ℤ
  spec : ∀ᶠ a in (I : Filter ℕ), ∀ t ∈ W.region a, AnalyticAt ℂ (G a) t ∧
    ‖G a t‖ ≤ Sampling.graphBound (u a) e ∧
    (W.f a t ∈ (Z a : Set X) → G a t ∘ idx = M.chart j (W.f a t)) ∧
    ∀ v, ((A a).map (eval (G a t))).mulVec (fderiv ℂ (G a) t v) = 0

namespace WindowGraph

variable {V} {W : M.SampleWindow I u κ j Z b} (H : V.WindowGraph W) {h : ℝ} {d : ℕ}

abbrev Velocities (g : ℝ) (d : ℕ) := W.Velocities H.G g d (selector H.idx)

theorem exists_samples (hb : M.BaseSamples I u h j Z b) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop) (hm : ∀ i, Moderate I u h (fun a => M.chart j (b a) i))
    (hk : h < κ) (hg : κ < g) (hc : ((5*(2+H.m):ℕ):ℝ) ≤ g) (he : ((H.e+1:ℕ):ℝ) ≤ g)
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d) :
    ∃ D : H.Velocities g d, ∀ i, Negligible I u h (fun a => M.chart j (b a) i - M.chart j (D.y a) i) := by
  apply W.exists_samples H.G hb hM hu hm hk hg hc he hd
  filter_upwards [H.spec] with a h t ht
  rw [mulVec_selector]
  exact ⟨(h _ ht).1,(h _ ht).2.1,(h _ ht).2.2.1⟩

def data (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d)
    (D : H.Velocities g d) (T : D.Representative) : V.SectorJetData I u g Z where
  k := d
  dim := hd
  m := H.m
  b := H.l
  s := n
  x := D.x
  z := T.z
  v := D.v
  sample := D.sample
  close := T.close
  gap := T.gap
  j := j
  idx := H.idx
  y := D.y
  base := D.base
  coords := by
    filter_upwards [D.germ,D.base.mem,H.spec] with a ha hy h
    have he := (h _ ha.1).2.2.1
    rw [ha.2.1] at he
    exact (he hy.1).symm
  B := T.B
  N := T.N
  P := fun _ => selector H.idx
  Q := fun _ => selector D.rows
  projection := fun _ _ => moderate_const hu _
  inverse := fun _ _ => moderate_const hu _
  left := D.left
  A := H.A
  low := H.low
  horizontal := D.horizontal (H.spec.mono fun a h t ht => ⟨(h _ ht).1,(h _ ht).2.2.2⟩)
  S := H.S

end WindowGraph
end
end ZilberPink.Coordinates.Variation
