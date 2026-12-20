import ZilberPink.GaloisFunctionField
import ZilberPink.RiemannArithmeticProjection
import ZilberPink.AOStabilizer

/-! Finite Galois orbits of continuous functions on the profinite fundamental group. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Arithmetic

variable {P : Finset ℂ} {x : punctured P} {K : Type}

def Stable (χ : Completed x → K) : Prop :=
  ∀ᶠ g in 𝓝 (1 : GalQ), ∀ σ : baseAut x, Extends σ.val g → ∀ a, χ (profiniteAction x σ a) = χ a

variable (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hx : IsAlgebraic ℚ x.val) {χ : Completed x → K}

theorem Stable.finite (h : Stable χ) : (traceOrbit (galoisAction hp hx) χ).Finite := by
  letI := compactSpace_galoisGroup hp hx
  let G := galoisGroup x
  let A := galoisAction hp hx
  have he : ∀ᶠ g : G in 𝓝 1, ∀ a, χ (A g a) = χ a := by
    filter_upwards [(continuous_subtype_val.tendsto (1:G)).eventually h] with g hg
    exact hg (extension g) (extends_extension g)
  apply IsLocallyConstant.range_finite
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have ht : Tendsto (fun b : G => b*g⁻¹) (𝓝 g) (𝓝 1) := by
    simpa only [mul_inv_cancel] using ((continuous_mul_const g⁻¹).tendsto g)
  filter_upwards [ht.eventually he] with b hb
  funext a
  have hu := hb (A g a)
  rw [←MulAut.mul_apply,←map_mul,inv_mul_cancel_right] at hu
  exact hu

theorem stable_of_finite [TopologicalSpace K] [T2Space K]
    (hc : Continuous χ) (h : (traceOrbit (galoisAction hp hx) χ).Finite) : Stable χ := by
  let G := galoisGroup x
  let f := fun g : G => fun a => χ (galoisAction hp hx g a)
  have hf : Continuous f := continuous_pi fun a =>
    hc.comp ((continuous_galoisAction hp hx).comp (f:=fun g : G => (g,a)) (continuous_id.prodMk continuous_const))
  have he : ∀ᶠ g in 𝓝 (1 : G), f g = f 1 := by
    have ht := (show (range f \ {f 1}).Finite from h.subset (fun _ hz => hz.1)).isClosed.isOpen_compl
    filter_upwards [hf.continuousAt.eventually (ht.eventually_mem (show f 1 ∈ _ from fun e => e.2 rfl))] with g hg
    by_contra hn
    exact hg ⟨mem_range_self g,hn⟩
  have ht := (isOpen_galoisGroup hp hx).isOpenMap_subtype_val.image_mem_nhds he
  filter_upwards [ht] with g hg σ hσ a
  obtain ⟨k,hk,rfl⟩ := hg
  rw [←galoisAction_eq hp hx k σ hσ]
  have hw := congrFun hk a
  change χ (galoisAction hp hx k a) = χ (galoisAction hp hx 1 a) at hw
  rw [map_one] at hw
  exact hw

theorem stable_iff_finite [TopologicalSpace K] [T2Space K] (hc : Continuous χ) :
    Stable χ ↔ (traceOrbit (galoisAction hp hx) χ).Finite := ⟨Stable.finite hp hx,stable_of_finite hp hx hc⟩

end
end ZilberPink.RiemannCover
