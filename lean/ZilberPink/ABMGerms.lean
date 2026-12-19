import ZilberPink.RealGroupOrbit
import ZilberPink.ZLInput

/-!
# Chart data without a reference group

For charts varying with the sample, keep the tangent
and displacement data separate from the comparison
of Hodge groups and heights.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Precision Separation Tensor
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

structure AffineGerms (L : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (Z : ℕ → Subvariety X) where
  k : ℕ
  dim : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = k
  m : ℕ
  b : ℕ
  s : ℕ
  x : ℕ → Vec m
  z : ℕ → Vec m
  v : ℕ → Matrix (Fin m) (Fin k) ℂ
  sample : Samples L u g x v
  close : ∀ i, Negligible L u g (fun a => x a i - z a i)
  gap : Gap L u g z
  j : Fin n
  idx : Fin n ↪ Fin m
  y : ℕ → X
  coords : ∀ᶠ a in (L : Filter ℕ), M.chart j (y a) = x a ∘ idx
  B : ProjectiveModel.BaseLocus (M := M) L u j Z y
  N : Locus.MaximalSystem L u z
  P : ℕ → Matrix (Fin s) (Fin m) ℂ
  Q : ℕ → Matrix (Fin k) (Fin s) ℂ
  projection : ∀ i j, Moderate L u g (fun a => P a i j)
  inverse : ∀ i j, Moderate L u g (fun a => Q a i j)
  left : ∀ᶠ a in (L : Filter ℕ), Q a * (P a * v a) = 1
  A : ℕ → Matrix (Fin b) (Fin m) (JetRing m)
  low : LowMatrix L u A
  horizontal : ∀ᶠ a in (L : Filter ℕ), systemAt A x a * v a = 0
  F : ∀ a, V.FrameChart (z a)
  recovers : ∀ᶠ a in (L : Filter ℕ), (F a).RecoversBase idx j
  lifts : ∀ᶠ a in (L : Filter ℕ), (F a).AffineLifts N.s (N.p a) (B.Y a)
  rows : ∀ᶠ a in (L : Filter ℕ), (F a).AffineRows N.s (N.p a) (systemAt A z a) (P a)
  S : Fin r × Fin r → MvPolynomial (Fin m) ℤ
  formula : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (z a),
    (∀ i ∈ N.s, MvPolynomial.eval w (N.p a i) = 0) →
      frameValue S w = ((F a).θ w)⁻¹ * (F a).S ((F a).π w)

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (D : V.AffineGerms I u g Z) {a₀ : X}

theorem AffineGerms.exists_input (hb : M.BaseSamples I u g D.j Z D.y)
    (h : ∀ᶠ a in (I : Filter ℕ), ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q a₀) H),
      pointBasisHeight V.weight V.label H ≤ u a ∧
      Filtered.rank (parabolicSpace V.label H)
        (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a (Z a) ∧
      frameValue D.S (D.x a) ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H) :
    Nonempty (V.AffineInput I u g Z) := by
  classical
  let T := {H : Mat r // Polarized V.weight V.label (V.Q a₀) H}
  let P (a : ℕ) (H : T) :=
    pointBasisHeight V.weight V.label H.val ≤ u a ∧
      Filtered.rank (parabolicSpace V.label H.val)
        (lieSpace (rational_pointGroup V.weight V.label H.val H.property.basis)) = V.data.a (Z a) ∧
      frameValue D.S (D.x a) ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H.val)) H.val
  let H (a : ℕ) : T := if ha : ∃ t, P a t then ha.choose else ⟨_,V.polarized _ _ (V.covers a₀)⟩
  have he : ∀ᶠ a in (I : Filter ℕ), P a (H a) := by
    filter_upwards [h] with a ha
    obtain ⟨B,hB,hp⟩ := ha
    have hh : ∃ t, P a t := ⟨⟨B,hB⟩,hp⟩
    rw [show H a = hh.choose from dif_pos hh]
    exact hh.choose_spec
  refine ⟨⟨D.k,D.dim,D.m,D.b,D.s,D.x,D.z,D.v,D.sample,D.close,D.gap,D.j,D.idx,D.y,hb,
    D.coords,D.B,D.N,D.P,D.Q,D.projection,D.inverse,D.left,D.A,D.low,D.horizontal,D.F,
    D.recovers,D.lifts,D.rows,fun _ => V.Q a₀,fun a => (H a).val,fun a => (H a).property,
    he.mono (fun _ ha => ha.1),he.mono (fun _ ha => ha.2.1.le),D.S,?_,D.formula⟩⟩
  filter_upwards [he] with a ha
  obtain ⟨hd,T,hT,hf⟩ := ha.2.2
  exact ⟨hd,fun _ hq => hq _ ⟨hd,T,realIdentityGroup_subset hT,hf⟩⟩

end
end ZilberPink.Coordinates.Variation
