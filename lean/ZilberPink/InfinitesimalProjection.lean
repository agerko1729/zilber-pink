import ZilberPink.InfinitesimalRegularKernel
import ZilberPink.ConstantRankImage

/-!
# Local images of the monodromy leaves under arithmetic parameter maps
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
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

variable {q k : ℕ} {f : Vec n → Vec q}

def select (s : Fin k → Fin q) : Vec q →L[ℂ] Vec k :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (s i)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    {m : Vec n → Y}

/-- On a monodromy leaf, independent projected velocities have
regular lifts. A germ of an embedded manifold is obtained at each
nearby point, including the center. -/
def Projected (C : Specialization.Chart p n) (m : Vec n → Y) (f : Vec n → Vec q) :=
  ∃ (k : ℕ) (s : Fin k → Fin q) (L : Vec n → Matrix (Fin n) (Fin k) ℂ), ArithmeticKernel.Regular C L ∧
    ∀ᶠ t in 𝓝 0,
      Module.finrank ℂ ((fderiv ℂ m t).toLinearMap.ker.map (fderiv ℂ f t).toLinearMap) = k ∧
      (∀ v, fderiv ℂ m t ((L t).mulVec v) = 0 ∧ select s (fderiv ℂ f t ((L t).mulVec v)) = v) ∧
      (∀ w, fderiv ℂ m t w = 0 → select s (fderiv ℂ f t w) = 0 → fderiv ℂ f t w = 0) ∧
      ConstantRank.ImageChart m f (select s) t

theorem projected_leaves {I : Type} [Fintype I] {A : Vec n → Matrix I (Fin n) ℂ}
    (hA : ArithmeticKernel.Regular C A)
    (hm : AnalyticAt ℂ m 0) (he : ∀ᶠ t in 𝓝 0, (fderiv ℂ m t).toLinearMap.ker = (A t).mulVecLin.ker)
    (hf : AnalyticAt ℂ f 0) (hB : ArithmeticKernel.Regular C (fun t => LinearMap.toMatrix' (fderiv ℂ f t).toLinearMap)) :
    Projected C m f := by
  haveI := FiniteDimensional.complete ℂ Y
  have hr : ∀ᶠ t in 𝓝 0, Module.finrank ℂ (fderiv ℂ m t).toLinearMap.range = (A 0).rank := by
    filter_upwards [hA.rank,he] with t ht he
    have h₁ := (fderiv ℂ m t).toLinearMap.finrank_range_add_finrank_ker
    have h₂ := (A t).mulVecLin.finrank_range_add_finrank_ker
    rw [he] at h₁
    exact (Nat.add_right_cancel (h₁.trans h₂.symm)).trans ht
  obtain ⟨k,s,L,hL,hp⟩ := hA.projection hB
  let B := fun t => LinearMap.toMatrix' (fderiv ℂ f t).toLinearMap
  have hD t : (B t).mulVecLin = (fderiv ℂ f t).toLinearMap :=
    LinearMap.ext fun v => LinearMap.toMatrix'_mulVec _ v
  have ht : ∀ᶠ t in 𝓝 0, ∀ w, fderiv ℂ m t w = 0 → select s (fderiv ℂ f t w) = 0 → fderiv ℂ f t w = 0 := by
    filter_upwards [he,hp] with t he hp w hw hz
    have h : (B t).mulVec w = fderiv ℂ f t w := DFunLike.congr_fun (hD t) w
    rw [← h] at hz ⊢
    exact hp.2.2 w (he.le hw) hz
  refine ⟨k,s,L,hL,?_⟩
  filter_upwards [he,hp,hm.eventually_analyticAt,hf.eventually_analyticAt,
    eventually_eventually_nhds.mpr hr,eventually_eventually_nhds.mpr ht] with t he hp hm hf hr ht
  have hh (v : Vec k) : fderiv ℂ m t ((L t).mulVec v) = 0 ∧ select s (fderiv ℂ f t ((L t).mulVec v)) = v := by
    obtain ⟨h₁,h₂⟩ := hp.2.1 v
    exact ⟨he.ge h₁,(congrArg (select s) (DFunLike.congr_fun (hD t) _).symm).trans h₂⟩
  have hc := ConstantRank.product_chart hm (hr.mono fun b hb => (hb.trans hr.self_of_nhds.symm).le)
  refine ⟨?_,hh,ht.self_of_nhds,hc.image hm hf _ (fun v => ⟨_,hh v⟩) ht⟩
  rw [he,← hD]
  exact hp.1

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
