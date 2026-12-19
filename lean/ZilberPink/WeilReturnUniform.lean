import ZilberPink.WeilReturnRate
import ZilberPink.AACDeligne

/-!
# Uniformity in the Hodge system

Fix a smooth irreducible base, a marking, substitutions and
a finite alphabet. Beyond a single threshold the short residue
test detects finite orbit for every variation of bounded rank.
The threshold in this argument is not effective.
-/

namespace ZilberPink.Coordinates

open Set Filter Arithmetic Trace Trace.ShortWords
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {d r : ℕ} {M : ProjectiveModel X d}
    (hs : M.Smooth) (x : X)

include hs in
theorem Variation.dyadicCharacter_eq_of_rationalIso (V W : Variation M r) (he : Nonempty (V.RationalTransportIso W)) :
    dyadicCharacter (V.integerPiMatrices x) = dyadicCharacter (W.integerPiMatrices x) := by
  apply (dense_eta _).equalizer (dyadicCharacter_continuous _) (dyadicCharacter_continuous _)
  funext g
  simp only [Function.comp_apply,dyadicCharacter_eta]
  have hh : (V.integerPiMatrices x g).trace = (W.integerPiMatrices x g).trace := by
    apply Int.cast_injective (α := ℂ)
    change (Int.castRingHom ℂ) _ = (Int.castRingHom ℂ) _
    rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace,V.integerPiMatrices_cast,W.integerPiMatrices_cast]
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    subst g
    exact (V.loop_trace_iff_rationalTransportIso W x hs).mpr he γ
  rw [hh]

variable {Γ : Type} [Group Γ] (α : Γ →* MulAut (M.LoopCompletion x)) (hc : ∀ g, Continuous (α g))
    {S : Set (M.Loops x)} (hS : S.Finite) (hg : Submonoid.closure S = ⊤)

include hs hc hS hg in
theorem ProjectiveModel.eventually_uniform_trace_test (R : ℕ) :
    ∀ᶠ n in atTop, ∀ r ≤ R, ∀ V : Variation M r,
      (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite ↔ Passes (V.integerPiMatrices x) α S n := by
  classical
  have h (r : ℕ) (V : Variation M r) : ∀ᶠ n in atTop,
      (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite ↔ Passes (V.integerPiMatrices x) α S n := by
    by_cases hf : (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite
    · exact (eventually_passes _ α hS hf).mono fun _ hp => iff_of_true hf hp
    exact (eventually_fails _ α hc hg hS (V.semisimple_integerPiMatrices hs x) hf).mono fun _ hp =>
      iff_of_false hf hp
  have h' (r : ℕ) : ∀ᶠ n in atTop, ∀ V : Variation M r,
      (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite ↔ Passes (V.integerPiMatrices x) α S n := by
    obtain ⟨L,hL⟩ := M.finite_rational_systems hs r
    filter_upwards [(eventually_all_finset L).mpr fun V _ => h r V] with n hn V
    obtain ⟨W,hw,he⟩ := hL V
    have he' := Variation.dyadicCharacter_eq_of_rationalIso hs x V W he
    simpa only [Variation.dyadicPi,finite_matrixOrbit_iff,Passes,smallValues,reducedConjugates,conjugates,he']
      using hn W hw
  filter_upwards [(eventually_all_finset (Finset.range (R+1))).mpr fun r _ => h' r] with n hn r hr V
  exact hn r (Finset.mem_range.mpr (by omega)) V

end
end ZilberPink.Coordinates
