import ZilberPink.ScottCompact
import ZilberPink.InertiaTrace
import ZilberPink.ZKPeriod

/-!
# Quasi-unipotence and centralizer bounds for Galois translates of meridians
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Trace RiemannCover RiemannCover.Inertia

variable {P : Finset ℂ} {x : Space P} {r : ℕ} (V : Variation (model P) r)
    {b : Place} {a d : (model P).Loops x}

theorem dyadic_meridian_power (ha : Meridian b (planeLoops x a)) :
    ∃ m : ℕ, 0 < m ∧ (V.dyadicPi x (eta _ a) ^ m - 1)^r = 0 := by
  let A := V.integerPiMatrices x a
  have hA : IsUnit A := (Group.isUnit a).map (V.integerPiMatrices x)
  obtain ⟨m,hm,he⟩ := (growth_of_meridian V ha).quasiUnipotent
    (hA.map (Int.castRingHom ℂ).mapMatrix) A rfl
  have hi : (A ^ m - 1)^r = 0 := by
    apply Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective
    change (Int.castRingHom ℂ).mapMatrix _ = (Int.castRingHom ℂ).mapMatrix 0
    rw [map_pow,map_sub,map_pow,map_one,map_zero]
    exact he
  refine ⟨m,hm,?_⟩
  rw [Variation.dyadicPi,dyadic_eta]
  have h := congrArg (Int.castRingHom ℚ_[2]).mapMatrix hi
  simpa only [map_pow,map_sub,map_one,map_zero] using h

theorem meridian_power_and_codim (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hx : IsAlgebraic ℚ (planePoint x).val) (g : RiemannCover.galoisGroup (planePoint x))
    (ha : Meridian b (planeLoops x a))
    (hd : Meridian (b.conjugate (extension g).val) (planeLoops x d)) {m : ℕ}
    (hm : (V.dyadicPi x (eta _ d) ^ m-1)^r = 0) :
    (V.dyadicPi x (galoisAction hP hx g (eta _ a)) ^ m-1)^r = 0 ∧
      Scott.codim (V.dyadicPi x (galoisAction hP hx g (eta _ a))) ≤
        Scott.codim (V.dyadicPi x (eta _ d)) := by
  have he (u : (model P).Loops x) : planeEquiv x (eta _ u) = eta _ (planeLoops x u) :=
    completedMap_eta _ _
  let ρ := (V.dyadicPi x).comp (planeEquiv x).symm.toMonoidHom
  have hc : Continuous ρ := (dyadic_continuous _).comp (planeEquiv_symm_continuous x)
  have ht (t) : ρ (planeEquiv x t) = V.dyadicPi x t := by
    change V.dyadicPi x ((planeEquiv x).symm (planeEquiv x t)) = _
    rw [MulEquiv.symm_apply_apply]
  have h := mem_closure_conjugates (extension g) ha hd 1 one_ne_zero
  rw [← he,← he] at h
  change RiemannCover.galoisAction hP hx g (planeEquiv x (eta _ a)) ∈ _ at h
  rw [← galoisAction_plane] at h
  have hu : planeEquiv x (galoisAction hP hx g (eta _ a)) ∈
      closure {u | ∃ (k : ℕ) (v : Completed (planePoint x)), u = v * planeEquiv x (eta _ d)^k * v⁻¹} := by
    refine closure_mono ?_ h
    rintro _ ⟨k,v,_,rfl⟩
    exact ⟨k,v,rfl⟩
  have H := Scott.power_and_codim ρ hc hu (m := m) (by rwa [ht])
  simpa only [ht] using H

end ZilberPink.Coordinates.AffineLine
