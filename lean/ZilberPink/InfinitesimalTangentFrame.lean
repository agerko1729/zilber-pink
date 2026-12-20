import ZilberPink.InfinitesimalSliceDirections
import ZilberPink.QCLeaf

/-!
# Arithmetic tangent frames for the level sets in ambient coordinates
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q} {a : Vec n}
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {M : Vec n → Y}

open Separation.Curve
variable [FiniteDimensional ℂ Y]

theorem chart_coordinate (C : Specialization.Chart p n) (i : Fin h) :
    RegularOverAlgebraics C.g (fun t => C.g t i) := by
  simpa only [MvPolynomial.eval₂_X] using RegularOverAlgebraics.polynomial (z := C.g) (MvPolynomial.X i)

/-- An injectively immersed analytic parametrization of the actual
level germ. Its derivative image has a regular frame in the original
ambient coordinates. -/
def FramedSlice (C : Specialization.Chart p n) (M : Vec n → Y) (a : Vec n)
    (s : Fin k → Fin h) (b : Vec k → Vec n) :=
  AnalyticAt ℂ b 0 ∧ b 0 = a ∧ (∀ᶠ t in 𝓝 0, M (b t) = M a) ∧
    (∀ᶠ y in 𝓝 a, M y = M a → b (select s (C.g y) - select s (C.g a)) = y) ∧
    TangentFrame (C.g ∘ b)

theorem projected_slices (hc : C.Regular) (hm : AnalyticAt ℂ M 0) (hp : Projected C M C.g) :
    ∃ (k : ℕ) (s : Fin k → Fin h), ∀ᶠ a in 𝓝 0, ∃ b : Vec k → Vec n, FramedSlice C M a s b := by
  haveI := FiniteDimensional.complete ℂ Y
  obtain ⟨k,s,L,hL,hl⟩ := hp
  let W := fun t => LinearMap.toMatrix' (fderiv ℂ C.g t).toLinearMap * L t
  have hW : ArithmeticKernel.Regular C W := (regular_jacobian hc (chart_coordinate C)).mul hL
  have ht := eventually_all.mpr fun i => eventually_all.mpr fun j => nearby_regular (hW i j)
  refine ⟨k,s,?_⟩
  filter_upwards [ht,eventually_eventually_nhds.mpr hl,C.analytic.eventually_analyticAt,hm.eventually_analyticAt,
    eventually_eventually_nhds.mpr C.coords] with a ht hl hg hm hcoord
  obtain ⟨b,hb,he,hv,hr,hi⟩ := image_slice s hl.self_of_nhds.2.2.2 hg
  have hd : Tendsto b (𝓝 0) (𝓝 a) := he ▸ hb.continuousAt.tendsto
  have hm' := hv.mono fun _ hy => hy.1
  refine ⟨b,hb,he,hm',?_,hi,W ∘ b,fun i j => ht i j k b hd,?_⟩
  · let z := fun y => select s (C.g y) - select s (C.g a)
    have hz : Tendsto z (𝓝 a) (𝓝 0) := by
      have h : ContinuousAt z a := ((select s).continuous.continuousAt.comp hg.continuousAt).sub continuousAt_const
      simpa only [z,sub_self] using h.tendsto
    filter_upwards [hr,hcoord,(hd.comp hz).eventually hcoord] with y hy h₁ h₂ h
    have he : C.g (b (z y)) = C.g y := hy h
    change C.g (b (z y)) ∘ C.idx = _ at h₂
    rw [he,h₁] at h₂
    exact (add_left_cancel h₂).symm
  exact image_directions hg hm hb he hm' (hl.mono fun _ h => ⟨h.2.1,h.2.2.1⟩)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
