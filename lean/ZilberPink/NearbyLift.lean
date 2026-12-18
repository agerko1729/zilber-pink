import ZilberPink.IntegralRoot
import ZilberPink.JointRoots
import ZilberPink.RootSeparator

/-!
# Openness of the integral projection on complex points

Prescribing a neighborhood of any finite tuple of coordinates
still allows a lift above each sufficiently close base point.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n d : ℕ} {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B]
    [Algebra (Pol d) B] [IsScalarTower ℂ (Pol d) B]
    [FaithfulSMul (Pol d) B] [Algebra.IsIntegral (Pol d) B]

theorem Above.near_lift {g : B →ₐ[ℂ] ℂ} {t : Vec d} (hg : Above g t) (b : Fin n → B)
    {U : Set (Vec n)} (hU : U ∈ 𝓝 (g ∘ b)) :
    ∀ᶠ v in 𝓝 t, ∃ h : B →ₐ[ℂ] ℂ, Above h v ∧ h ∘ b ∈ U := by
  let f := fun i => minpoly (Pol d) (b i)
  have hm (i) : (f i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (b i))
  obtain ⟨q, hq⟩ := exists_root_separator hm t (g ∘ b)
  obtain ⟨V, hV, htuple⟩ := roots_near_tuple hm hq hU
  let x := MvPolynomial.aeval b q
  have he (h : B →ₐ[ℂ] ℂ) : h x = MvPolynomial.eval (h ∘ b) q :=
    MvPolynomial.comp_aeval_apply b h q
  rw [← he] at hV
  have hroot := roots_near (minpoly.monic (Algebra.IsIntegral.isIntegral x)) (hg.root x) hV
  filter_upwards [hroot, htuple] with v hv ht
  obtain ⟨w, hw, heq⟩ := hv
  obtain ⟨h, hh, hval⟩ := lift_root x v w heq
  change Above h v at hh
  exact ⟨h, hh, ht (h ∘ b) (fun i => hh.root (b i)) ((he h) ▸ (hval.symm ▸ hw))⟩

include d in
theorem frequently_point_ne (b : Fin n → B) {a : B} (ha : a ≠ 0) (g : B →ₐ[ℂ] ℂ) :
    ∃ᶠ y in 𝓝 (g ∘ b), ∃ h : B →ₐ[ℂ] ℂ, y = h ∘ b ∧ h a ≠ 0 := by
  obtain ⟨p, hp, hp'⟩ := exists_base_test (d := d) ha
  obtain ⟨t, ht⟩ := exists_above (d := d) g
  intro hn
  obtain ⟨v, hv, h, hh, hneg⟩ := ((frequently_eval_ne hp t).and_eventually (ht.near_lift b hn)).exists
  exact hneg ⟨h, rfl, hp' v h hh hv⟩

end ZilberPink.PrimeChart
