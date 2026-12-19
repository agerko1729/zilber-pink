import ZilberPink.MovingSamplesGraph
import ZilberPink.AASRepresentative

/-!
# Horizontal equations for the simultaneously selected velocities
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

def selector (idx : Fin n → Fin m) : Matrix (Fin n) (Fin m) ℂ :=
  (1 : Matrix (Fin m) (Fin m) ℂ).submatrix idx id

theorem mulVec_selector (idx : Fin n → Fin m) (v : Vec m) :
    (selector idx).mulVec v = v ∘ idx := by
  change (1 : Matrix (Fin m) (Fin m) ℂ).mulVec v ∘ idx = _
  rw [Matrix.one_mulVec]

variable {W G} {P : Matrix (Fin n) (Fin m) ℂ} (D : W.Velocities G g d P)

def Velocities.x (a : ℕ) := W.graph G a (D.y a)

theorem Velocities.left : ∀ᶠ a in (L : Filter ℕ), selector D.rows * (P * D.v a) = 1 := by
  filter_upwards [D.germ] with a ha
  obtain ⟨B,hB⟩ := ha.2.2.2
  change ((1 : Matrix (Fin n) (Fin n) ℂ) * (P * D.v a)).submatrix D.rows id = _
  rw [Matrix.one_mul,hB.one]

theorem Velocities.horizontal {l : ℕ} {A : ℕ → Matrix (Fin l) (Fin m) (JetRing m)}
    (hA : ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ W.region a, AnalyticAt ℂ (G a) t ∧
      ∀ v, ((A a).map (eval (G a t))).mulVec (fderiv ℂ (G a) t v) = 0) :
    ∀ᶠ a in (L : Filter ℕ), systemAt A D.x a * D.v a = 0 := by
  filter_upwards [D.germ,D.base.mem,hA] with a ha hy hh
  obtain ⟨B,hB⟩ := ha.2.2.2
  let p : Vec n →L[ℂ] Vec W.dim := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (W.π i)
  let q := p ∘ M.chart j ∘ B.g
  have hq : DifferentiableAt ℂ q 0 := p.differentiableAt.comp _
    (B.plot.analytic_chart (B.center.symm ▸ hy.2)).differentiableAt
  have he : q 0 = M.chart j (D.y a) ∘ W.π := by dsimp only [q, Function.comp_apply]; rw [B.center]; rfl
  obtain ⟨hG,hv⟩ := hh _ (he.symm ▸ ha.1)
  ext i k
  change (systemAt A D.x a).mulVec ((D.v a).col k) i = 0
  obtain ⟨t,ht,_⟩ := hB.lifts k
  change (D.v a).col k = fderiv ℂ (G a ∘ q) 0 t at ht
  rw [ht,fderiv_comp _ hG.differentiableAt hq,ContinuousLinearMap.comp_apply]
  change ((A a).map (eval (G a (M.chart j (D.y a) ∘ W.π)))).mulVec _ i = 0
  rw [← he,hv]
  rfl

structure Velocities.Representative (D : W.Velocities G g d P) where
  z : ℕ → Vec m
  close : ∀ i, Negligible L u g (fun a => D.x a i - z a i)
  gap : Gap L u g z
  B : BaseLocus (M := M) L u j Z D.y
  N : Locus.MaximalSystem L u z

theorem Velocities.exists_representative (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) :
    Nonempty D.Representative := by
  obtain ⟨B⟩ := D.base.exists_locus hu.2
  obtain ⟨z,N,hc,hg,_⟩ := exists_residue_prime hu D.sample.point
  exact ⟨⟨z,hc,hg,B,N⟩⟩

end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel
