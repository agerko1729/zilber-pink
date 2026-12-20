import ZilberPink.TangentMotionKernel

/-!
# Integration of every lifted unmarked tangent direction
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

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

open ConstantRank GaugeFamily
variable {k : ℕ} (D : Specialization.Chart (source C 0) k)

theorem unmarked_immersion : Injective (fderiv ℂ D.g 0) := by
  let π := select D.idx
  have he : π ∘ D.g =ᶠ[𝓝 0] fun t => π (source C 0) + t := D.coords
  have hi : Injective (fderiv ℂ (π ∘ D.g) 0) := by
    rw [he.fderiv_eq,fderiv_const_add,fderiv_fun_id]
    exact injective_id
  rw [fderiv_comp _ π.differentiableAt D.analytic.differentiableAt,π.fderiv] at hi
  exact fun _ _ h => hi (congrArg π h)

include H in
theorem HodgeChart.liftable_of_velocities (hx : IsAlgebraic ℚ x.val) (hD : LiftsVelocities C W x.val D) :
    Liftable H.loops (source C) := by
  apply ((H.loop_leaves hx).liftable D (regular_base h r C.g)).2
  let F := (fderiv ℂ D.g 0).toLinearMap
  have he : F.range ≤ (fderiv ℂ H.loops 0).toLinearMap.ker.map (fderiv ℂ (source C) 0).toLinearMap := by
    rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha,hv⟩ := hD b
    rw [H.loop_kernel.self_of_nhds.2]
    exact ⟨a,hv,ha⟩
  have hi : Injective F := unmarked_immersion D
  have hh := Submodule.finrank_mono he
  rw [LinearMap.finrank_range_of_inj hi] at hh
  simpa only [Module.finrank_pi,Fintype.card_fin,projectedRank] using hh

include H in
theorem HodgeChart.velocities_of_liftable (hl : Liftable H.loops (source C)) :
    LiftsVelocities C W x.val D := by
  obtain ⟨J,hJ,h₀,he⟩ := hl
  let L := J ∘ D.g
  have hL : AnalyticAt ℂ L 0 := hJ.comp_of_eq D.analytic D.center
  have hc : L 0 = 0 := (congrArg J D.center).trans h₀
  have ht := D.analytic.continuousAt.tendsto
  rw [D.center] at ht
  have hh : ∀ᶠ t in 𝓝 0, H.loops (L t) = H.loops 0 ∧ source C (L t) = D.g t :=
    ((ht.eventually he).and D.lands).mono (fun _ h => h.1 (mem_parameterClosure.mpr h.2))
  have hm : H.loops ∘ L =ᶠ[𝓝 0] fun _ => H.loops 0 := hh.mono fun _ h => h.1
  have hf : source C ∘ L =ᶠ[𝓝 0] D.g := hh.mono fun _ h => h.2
  have hF : AnalyticAt ℂ (source C) 0 := (analytic_base h r _).comp C.analytic
  have hs := hf.fderiv_eq (𝕜:=ℂ)
  rw [fderiv_comp _ (hc.symm ▸ hF.differentiableAt) hL.differentiableAt,hc] at hs
  have ho : DifferentiableAt ℂ H.loops (L 0) := by rw [hc];exact H.loop_kernel.self_of_nhds.1.differentiableAt
  have hv : (fderiv ℂ H.loops 0).comp (fderiv ℂ L 0) = 0 := by
    have hz := (ho.hasFDerivAt.comp _ hL.differentiableAt.hasFDerivAt).unique
      ((hasFDerivAt_const (𝕜:=ℂ) (H.loops 0) (0 : Vec k)).congr_of_eventuallyEq hm)
    rwa [hc] at hz
  intro b
  refine ⟨fderiv ℂ L 0 b,DFunLike.congr_fun hs b,?_⟩
  change _ ∈ (tangentMap (active C (basis W)) x.val 0).ker
  rw [← H.loop_kernel.self_of_nhds.2]
  exact DFunLike.congr_fun hv b

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
