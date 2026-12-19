import ZilberPink.DyadicIndexStable
import ZilberPink.DyadicIndexFlow
import ZilberPink.DyadicIndexFrame
import ZilberPink.DyadicLieComparison

/-!
# A finite bound for invariant detection from integral Lie generators

The test works for the full integral local group at two.
Its bound is linear in the entry bound for integral Lie
generators and quadratic in the adapted frame weight.
The precision does not enter the bound.
-/

namespace ZilberPink.Coordinates.PadicLie

open Set Filter DyadicOrbit DyadicOrbit.MatrixRows DyadicOrbit.ShortRows NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
local notation "R" => ℤ_[2]

variable {r d : ℕ} {G : Set (Mat r)} (hG : RationalGroup G)

def LieBound (H : ℕ) : Prop :=
  ∃ (l : ℕ) (X : Fin l → Square r ℤ),
    Submodule.span ℂ (range (fun k => (X k).map (Int.castRingHom ℂ))) = lieSpace hG ∧
      ∀ k i j, (X k i j).natAbs ≤ H

private theorem regular (i j : Fin (Poly.width r d)) :
    FrameRegular (fun B : Mat r => Poly.operator d B i j) := by
  have h := FrameRegular.eval_polynomial (fun a : Fin r × Fin r => FrameRegular.entry a.1 a.2)
    ((Poly.universal i j).map (Int.castRingHom ℂ))
  change FrameRegular (fun B : Mat r => MvPolynomial.eval (coordinates B) _) at h
  simpa only [MvPolynomial.eval_map,Poly.eval_universal,Poly.operator] using h

private theorem deriv_exp (X : Mat r) (i j : Fin (Poly.width r d)) :
    HasDerivAt (fun t : ℂ => Poly.operator d (exp (t • X)) i j) (Poly.velocity d ℂ X i j) 0 := by
  apply Poly.deriv_operator d (B := fun t : ℂ => exp (t • X)) (by simp)
  intro s t
  let p := (Matrix.entryLinearMap ℂ ℂ s t).toContinuousLinearMap
  have hf : HasDerivAt (fun t : ℂ => exp (t • X)) X 0 := by
    simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const X (0:ℂ)
  exact p.hasFDerivAt.comp_hasDerivAt 0 hf

def detectionConstant (r d : ℕ) := Action.derivativeScale (Poly.width r d) * Poly.velocityBound r d

theorem stable_of_long_characters (hc : IsPreconnected G) {H : ℕ} (hb : LieBound hG H)
    {D : Submodule R (Space (Poly.width r d))} (hD : (coefficientAction (representation (group hG 2)) d).Stable D)
    {F : Frame (Poly.width r d)} {J : Finset (Fin (Poly.width r d))} {m : ℕ}
    (hm : D ≤ F.space J ⊔ multiples (Space (Poly.width r d)) m)
    (hl : ∀ f, F.Character f J D m → detectionConstant r d * H * F.weight * F.weight < maxHeight f) :
    (coefficientAction (representation (group hG 2)) d).Stable (F.space J) := by
  obtain ⟨n,X,hs,hX⟩ := hb
  let Y := fun k => (X k).map (Int.castRingHom ℂ)
  let U := F.spanAt J ℂ
  have hp (k : Fin n) : MapsTo (Poly.velocity d ℂ (Y k)).mulVec U U := by
    apply (F.preserves_iff J _).mp
    rw [show Y k = _ from rfl,Poly.velocity_cast,F.preserves_map J _ Int.cast_injective]
    have hx : Y k ∈ lieSpace hG := hs ▸ Submodule.subset_span (mem_range_self k)
    refine F.preserves_of_short J _ (Action.derivativeScale_ne _) hm (velocity_on_stable hG hD hx) ?_
    intro f hf
    refine lt_of_le_of_lt ?_ (hl f hf)
    have hv := Poly.velocity_size d (X k) (hX k)
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    unfold detectionConstant
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hv
  have hg := invariant_of_generators hG hc (Poly.operator d) regular (Poly.operator_one d)
    (fun A _ B _ => Poly.operator_mul d A B) Y hs (fun k => Poly.velocity d ℂ (Y k))
    (fun k => deriv_exp (Y k)) hp
  obtain ⟨e⟩ := padic_complex_embedding 2
  intro g v hv
  let T := representation (group hG 2) g
  have ht : T.map (onIntegers e) ∈ G := (points_iff hG e _).mp g.property
  have h := (F.preserves_iff J _).mpr (hg _ ht)
  rw [← Poly.operator_map,F.preserves_map J _ (onIntegers_injective e)] at h
  rw [action_operator]
  exact (F.preserves_iff J _).mp h hv

theorem detection_of_lieBound {G : ℕ → Set (Mat r)} (hG : ∀ i, RationalGroup (G i)) {I : Ultrafilter ℕ}
    {u m H : ℕ → ℕ} (hu : Tendsto u (I : Filter ℕ) atTop) (hH : Subpower I H u)
    (hg : ∀ᶠ i in (I : Filter ℕ), IsPreconnected (G i) ∧ LieBound (hG i) (H i)) :
    InvariantDetection I u m (fun i => coefficientAction (representation (group (hG i) 2)) d) := by
  intro F J Δ hF hd hl
  obtain ⟨b,_,hb⟩ := hl
  have ht := ((subpower_const hu (detectionConstant r d)).mul hH).mul hF
  filter_upwards [hg,hd,hb,(ht.mul hF) b] with i hgi hdi hbi hti
  refine stable_of_long_characters (hG i) hgi.1 hgi.2 hdi.2.2 hdi.2.1 fun f hf => ?_
  exact lt_of_not_ge fun he => (hbi f hf).not_ge ((Nat.pow_le_pow_left he b).trans hti)

end
end ZilberPink.Coordinates.PadicLie
