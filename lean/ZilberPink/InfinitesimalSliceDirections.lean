import ZilberPink.InfinitesimalSlices

/-!
# The derivative image of a holomorphic map contained in a monodromy level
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

variable {s : Fin k → Fin q} {L : Vec n → Matrix (Fin n) (Fin k) ℂ} {b : Vec k → Vec n}
    [FiniteDimensional ℂ Y]

/-- Project a derivative along the fiber and lift its selected
coordinates. The difference is a tangent with zero projection. -/
theorem image_directions (hf : AnalyticAt ℂ f a) (hm : AnalyticAt ℂ M a) (hb : AnalyticAt ℂ b 0)
    (he : b 0 = a) (hv : ∀ᶠ t in 𝓝 0, M (b t) = M a)
    (hl : ∀ᶠ t in 𝓝 a,
      (∀ v, fderiv ℂ M t ((L t).mulVec v) = 0 ∧ select s (fderiv ℂ f t ((L t).mulVec v)) = v) ∧
      (∀ w, fderiv ℂ M t w = 0 → select s (fderiv ℂ f t w) = 0 → fderiv ℂ f t w = 0)) :
    ∀ᶠ t in 𝓝 0, (fderiv ℂ (f ∘ b) t).toLinearMap.range ≤
      (LinearMap.toMatrix' (fderiv ℂ f (b t)).toLinearMap * L (b t)).mulVecLin.range := by
  haveI := FiniteDimensional.complete ℂ Y
  have ht : Tendsto b (𝓝 0) (𝓝 a) := he ▸ hb.continuousAt.tendsto
  filter_upwards [ht.eventually hl,ht.eventually hf.eventually_analyticAt,ht.eventually hm.eventually_analyticAt,
    hb.eventually_analyticAt,eventually_eventually_nhds.mpr hv] with t hl hf hm hb hv
  have hz : M ∘ b =ᶠ[𝓝 t] fun _ => M a := hv
  have h₀ := hz.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp t hm.differentiableAt hb.differentiableAt,fderiv_const_apply] at h₀
  rw [fderiv_comp t hf.differentiableAt hb.differentiableAt]
  rintro _ ⟨u,rfl⟩
  let w := fderiv ℂ b t u
  let v := select s (fderiv ℂ f (b t) w)
  have h₁ : fderiv ℂ M (b t) w = 0 := DFunLike.congr_fun h₀ u
  have h₂ := hl.1 v
  have h₃ : fderiv ℂ f (b t) (w - (L (b t)).mulVec v) = 0 :=
    hl.2 _ (by rw [map_sub,h₁,h₂.1,sub_self]) (by rw [map_sub,map_sub,h₂.2];exact sub_self _)
  rw [map_sub,sub_eq_zero] at h₃
  refine ⟨v,?_⟩
  change (LinearMap.toMatrix' (fderiv ℂ f (b t)).toLinearMap * L (b t)).mulVec v = _
  rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  exact h₃.symm

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
