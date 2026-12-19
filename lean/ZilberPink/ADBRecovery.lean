import ZilberPink.ADBHom
import ZilberPink.ADBModulo

/-!
# Recovering matrix entries on a graded piece

The three tests are real linear. Opposition identifies
the common kernel, so each relevant entry factors
through the tests by a continuous linear map.
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

private theorem projection (U : Submodule ℂ (Mat r)) :
    ∃ L : Mat r →ₗ[ℝ] Mat r, ∀ T, L T = 0 ↔ T ∈ U := by
  obtain ⟨B,hB⟩ := U.exists_isCompl
  exact ⟨(B.projection U hB.symm).restrictScalars ℝ,fun _ => Submodule.projection_apply_eq_zero_iff hB.symm⟩

private theorem factor {J : Type} [AddCommGroup J] [Module ℝ J]
    (P : Mat r →ₗ[ℝ] J) (L : Mat r →ₗ[ℝ] ℂ) (he : ∀ T, P T = 0 → L T = 0) :
    ∃ A : J →ₗ[ℝ] ℂ, ∀ T, A (P T) = L T := by
  obtain ⟨f,hf⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  obtain ⟨A,hA⟩ := (L.comp f).exists_extend
  refine ⟨A,fun T => (LinearMap.congr_fun hA (P.rangeRestrict T)).trans ?_⟩
  have hz : P (f (P.rangeRestrict T)) = P T :=
    congrArg Subtype.val (LinearMap.congr_fun hf (P.rangeRestrict T))
  have hh := he (f (P.rangeRestrict T) - T) (by rw [map_sub,hz,sub_self])
  rwa [map_sub,sub_eq_zero] at hh

variable {l' : Filter α}

theorem recover {k p q : ℤ} (hk : k < p+q) (s : E.Idx F) (hs : k ≤ E.degree F s)
    (hw : ∀ᶠ x in l', X x ∈ E.weight F k) {A B : Mat r}
    (hf : ModLimit l' X (E.filt F p ⊔ E.weight F (k-1)) A)
    (hg : ModLimit l' (bar ∘ X) (E.filt F q ⊔ E.weight F (k-1)) B) :
    ∃ c : ℂ, (A = 0 → B = 0 → c = 0) ∧ Tendsto (fun x => E.entry F s (X x)) l' (𝓝 c) := by
  obtain ⟨L,hL⟩ := projection (E.weight F k)
  obtain ⟨M,hM⟩ := projection (E.filt F p ⊔ E.weight F (k-1))
  obtain ⟨P,hP⟩ := projection (E.filt F q ⊔ E.weight F (k-1))
  let V := L.prod (M.prod (P.comp bar))
  have he (T : Mat r) (ht : V T = 0) : E.entry F s T = 0 := by
    have ha : L T = 0 := congrArg Prod.fst ht
    have hb : M T = 0 := congrArg (fun x => x.2.1) ht
    have hc : P (bar T) = 0 := congrArg (fun x => x.2.2) ht
    have hh := E.opposed F ((hL _).mp ha) ((hM _).mp hb) ((hP _).mp hc) hk
    exact (E.weight_iff F _ _).mp hh s (by omega)
  obtain ⟨R,hR⟩ := factor V ((E.entry F s).restrictScalars ℝ) he
  refine ⟨R (L 0,M A,P B),fun ha hb => ?_,?_⟩
  · rw [ha,hb,map_zero,map_zero,map_zero]
    exact map_zero R
  have hw' := (ModLimit.of_mem hw).test L (fun T ht => (hL T).mpr ht)
  have hf' := hf.test M (fun T ht => (hM T).mpr ht)
  have hg' := hg.test P (fun T ht => (hP T).mpr ht)
  have hv := hw'.prodMk_nhds (hf'.prodMk_nhds hg')
  exact ((R.continuous_of_finiteDimensional.tendsto _).comp hv).congr' (.of_forall fun x => hR (X x))

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
