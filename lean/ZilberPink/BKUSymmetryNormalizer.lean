import ZilberPink.BKUAnchorSimpleIdeal
import ZilberPink.ABATorus

/-!
# Monodromy invariance of a complex matrix space

No rational structure on the space of infinitesimal symmetries is needed.
Conjugation is regular on GL, so preservation of a complex linear space
passes to the Zariski closure of the loop matrices.
-/

namespace ZilberPink.Coordinates

open Set Matrix
noncomputable section

variable {r : ℕ}

private theorem regular_dual_conjugation (f : Mat r →ₗ[ℂ] ℂ) (U : Mat r) :
    FrameRegular (fun T => f (T * U * T⁻¹)) := by
  have he (A : Mat r) : f A = ∑ i, ∑ j, A i j * f (Matrix.single i j 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  have h (i j : Fin r) : FrameRegular (fun T : Mat r => (T * U * T⁻¹) i j) :=
    FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.entry i l).mul (FrameRegular.const (U l k))).mul (FrameRegular.inv_entry k j)
  rw [show (fun T : Mat r => f (T * U * T⁻¹)) = _ from funext (fun T => he (T * U * T⁻¹))]
  exact FrameRegular.sum _ fun i => FrameRegular.sum _ fun j =>
    (h i j).mul (FrameRegular.const _)

theorem matrixClosure_le_complex_normalizer (Γ : Subgroup (RationalChange r))
    (S : Submodule ℂ (Mat r)) (h : ∀ e ∈ Γ, MapsTo e.act S S) :
    matrixClosure Γ ⊆ normalizer S := by
  intro T ht
  refine ⟨ht.1, fun U hu => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S _).mp ?_⟩
  intro f hf
  refine (regular_dual_conjugation f U).zero_of_mem_closure ?_ ?_ ht
  · rintro _ ⟨e,_,rfl⟩
    exact e.det_left_ne_zero
  rintro _ ⟨e,he,rfl⟩
  rw [Matrix.inv_eq_right_inv e.lv]
  exact (Submodule.mem_dualAnnihilator _).mp hf _ (h e he hu)

/-- The matrix space has no proper nonzero complex Lie ideal. -/
def NoProperComplexIdeal (L : Submodule ℂ (Mat r)) : Prop :=
  ∀ J : Submodule ℂ (Mat r), J ≤ L →
    (∀ A ∈ L, ∀ T ∈ J, A * T - T * A ∈ J) → J = ⊥ ∨ J = L

theorem NoProperComplexIdeal.conjugate {L M : Submodule ℂ (Mat r)} (h : NoProperComplexIdeal L)
    (e : RationalChange r) (hf : MapsTo e.act L M) (hg : MapsTo e.reverse.act M L) :
    NoProperComplexIdeal M := by
  intro J hj ht
  let K := J.comap (sandwich e.l e.v)
  have hkl : K ≤ L := by
    intro A hA
    have he : e.reverse.act (e.act A) ∈ L := hg (hj hA)
    rwa [e.reverse_act] at he
  have hb : ∀ A ∈ L, ∀ T ∈ K, A * T - T * A ∈ K := by
    intro A hA T hT
    change sandwich e.l e.v (A * T - T * A) ∈ J
    rw [map_sub]
    change e.act (A * T) - e.act (T * A) ∈ J
    rw [e.act_mul,e.act_mul]
    exact ht _ (hf hA) _ hT
  rcases h K hkl hb with he | he
  · left
    refine bot_unique fun A hA => ?_
    have ha : e.reverse.act A ∈ K := by
      change e.act (e.reverse.act A) ∈ J
      rwa [e.act_reverse]
    have hz : e.reverse.act A = 0 := he.le ha
    change A = 0
    rw [← e.act_reverse A,hz]
    exact map_zero (sandwich e.l e.v)
  right
  refine le_antisymm hj fun A hA => ?_
  have ha : e.act (e.reverse.act A) ∈ J := he.ge (hg hA)
  rwa [e.act_reverse] at ha

namespace Variation

variable {B : ModelObj} (V : Variation B.M r)

theorem noProperComplexIdeal_at {z : B.X}
    (h : NoProperComplexIdeal (lieSpace (V.rational_algebraicMonodromy z))) (x : B.X) :
    NoProperComplexIdeal (lieSpace (V.rational_algebraicMonodromy x)) := by
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point z) (B.M.point x)
  have hg := V.transport_maps_algebraicMonodromy γ.symm
  rw [V.transportChange_symm] at hg
  exact h.conjugate (V.transportChange γ)
    ((V.transportChange γ).maps_lie (V.transport_maps_algebraicMonodromy γ))
    ((V.transportChange γ).reverse.maps_lie hg)

theorem noProperComplexIdeal_of_simple (z : B.X) [LieAlgebra.IsSimple ℂ (V.monodromyLie z)] :
    NoProperComplexIdeal (lieSpace (V.rational_algebraicMonodromy z)) := by
  intro J hj ht
  let I : LieIdeal ℂ (V.monodromyLie z) :=
    { toSubmodule := J.comap (V.monodromyLie z).toSubmodule.subtype
      lie_mem := fun {A T} hT => ht A.val A.property T.val hT }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with he | he
  · left
    refine bot_unique fun A hA => ?_
    let X : V.monodromyLie z := ⟨A,hj hA⟩
    have hx : X ∈ I := hA
    rw [he] at hx
    exact congrArg Subtype.val ((LieSubmodule.mem_bot _).mp hx)
  right
  refine le_antisymm hj fun A hA => ?_
  change (⟨A,hA⟩ : V.monodromyLie z) ∈ I
  rw [he]
  trivial

end Variation
end
end ZilberPink.Coordinates
