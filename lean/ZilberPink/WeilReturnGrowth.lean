import ZilberPink.WeilReturnComparison
import ZilberPink.WeilResidueTests
import ZilberPink.YARealization
import ZilberPink.AJSeparated
import ZilberPink.AAIPi

/-!
# Exponential growth of reduced traces in an infinite orbit

For an integral semisimple system the loss is bounded by a
single constant independent of the precision. This applies
to every polarized variation on a smooth irreducible base.
-/

namespace ZilberPink.Trace.ShortWords

open Function Set Arithmetic

variable {G Γ : Type} [Group G] [Group Γ] {r : ℕ} (ρ : G →* Matrix (Fin r) (Fin r) ℤ)
    (α : Γ →* MulAut (Completion G)) (hc : ∀ g, Continuous (α g)) {S : Set G}
    (hg : Submonoid.closure S = ⊤) (hS : S.Finite)

include hc hg hS in
theorem infinite_orbit_growth (hρ : (matrixRep (castRep ρ ℂ)).IsSemisimpleRepresentation)
    (h : ¬ (traceOrbit α (matrixTrace (dyadic ρ))).Finite) :
    ∃ A : ℕ, ∀ m : ℕ, 2^m ≤ A * (reducedConjugates ρ α m).ncard := by
  classical
  have hne : 0 < r := by
    by_contra! hh
    have hr : r = 0 := by omega
    subst r
    apply h
    refine (finite_singleton (fun _ : Completion G => (0:ℚ_[2]))).subset ?_
    rintro _ ⟨g,rfl⟩
    funext a
    change (dyadic ρ (α g a)).trace = 0
    simp [Matrix.trace]
  haveI : Nonempty (Fin r) := ⟨⟨0,hne⟩⟩
  letI := hS.fintype
  haveI := hρ
  have hu : Subgroup.closure (range (Subtype.val : S → G)) = ⊤ := by
    rw [Subtype.range_coe]
    apply top_unique
    intro a _
    exact (show Submonoid.closure S ≤ (Subgroup.closure S).toSubmonoid from
      Submonoid.closure_le.mpr Subgroup.subset_closure) (by rw [hg]; trivial)
  obtain ⟨_,T,M,x,hι,_,hα,hd,he⟩ := exists_trace_markings ρ ℂ _ hu α hc
  have hchar := Markings.coefficient_eq_dyadicCharacter ρ M x hι he
  have hi : ¬ (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite := by
    rwa [hα,hchar,← finite_matrixOrbit_iff]
  have hr (m : ℕ) : M.readings x m = reducedConjugates ρ α m := by
    rw [Markings.readings,hα,hchar]
    rfl
  have hf := finite_reducedConjugates ρ α hc hg hS
  obtain ⟨B,hB⟩ := M.readings_growth x hd hi (fun m => (hr m).symm ▸ hf m)
  refine ⟨2^B,fun m => ?_⟩
  rcases le_total B m with hBm | hmB
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hBm
    nth_rw 1 [pow_add]
    rw [← hr]
    exact Nat.mul_le_mul_left _ (hB n)
  have hn : (reducedConjugates ρ α m).Nonempty := (range_nonempty _).image _
  exact (Nat.pow_le_pow_right (by norm_num) hmB).trans (Nat.le_mul_of_pos_right _ ((ncard_pos (hf m)).mpr hn))

end ZilberPink.Trace.ShortWords

namespace ZilberPink.Coordinates.Variation

open ZilberPink.Arithmetic

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (x : X)

include hs in
theorem semisimple_integerPiMatrices : (matrixRep (Trace.castRep (V.integerPiMatrices x) ℂ)).IsSemisimpleRepresentation := by
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices x
  apply (semisimple_iff_traceSeparates _).mpr
  exact (V.integral_monodromy_trace_field hs x ℂ R hR).of_span_eq
    (congrArg (Submodule.span ℂ) (V.integerPi_cast_range x ℂ R hR))

end ZilberPink.Coordinates.Variation
