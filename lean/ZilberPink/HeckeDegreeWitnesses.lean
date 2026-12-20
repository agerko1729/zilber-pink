import ZilberPink.HeckeDegreePowers
import ZilberPink.HeckeDegreeLocus
import ZilberPink.IsogenyHeightWitnesses

/-!
# Subpower bit lengths only on frozen matches of optimal members

With this restricted determinant test the whole optimal member
witnesses the height at every one of its points. The two period
jet tests in the finiteness theorem remain separate inputs.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Set Coordinates AffineLine Factors
noncomputable section

variable {I : Type} [Finite I] {S D : ModelObj} {hS : S.M.StableOverAlgebraics}
    {f : I → S.X → Space twice} {W : WeightedVariation S.M 1}

open Filter Precision ModelObj

def FrozenBits (W : WeightedVariation S.M 1) (f : I → S.X → Space twice) (A : Set S.X) : Prop :=
  ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ Y ∈ optima W.V.data.e (S.M.arithmeticInside A),
    S.M.chartCost Y ≤ b → FrozenIndices f Y (2^H b)

theorem Presentation.bits_of_frozen (P : Presentation W (values f)) (h : ArithmeticParameters hS f)
    {A : Set S.X} (he : FrozenBits W f A) :
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ Y ∈ optima W.V.data.e (S.M.arithmeticInside A),
      S.M.chartCost Y ≤ b → W.V.intrinsicHeight Y ≤ 2^H b := by
  obtain ⟨N,hN⟩ := P.height_of_frozen S.smooth h
  obtain ⟨H,hH,he⟩ := he
  let k := fun b => max (H b) (bandBits b * 2)
  have hk : Subpower atTop k id := hH.max ((subpower_bandBits tendsto_id).mul (subpower_const tendsto_id 2))
  refine ⟨fun b => k b * N,hk.mul (subpower_const tendsto_id _),?_⟩
  filter_upwards [eventually_ge_atTop 2,he] with b hb he Y hy hle
  have h₁ : 2+S.M.chartCost Y ≤ 2^k b :=
    (show 2+S.M.chartCost Y ≤ b^2 by nlinarith only [hb,hle]).trans
      ((bits_power b 2).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  have h₂ : FrozenIndices f Y (2^k b) := fun i j hi hj x hx hn =>
    (he Y hy hle i j hi hj x hx hn).trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  rw [pow_mul]
  exact hN hy.1.2 h₁ h₂

theorem Presentation.witnesses_of_frozen (P : Presentation W (values f)) (h : ArithmeticParameters hS f)
    {A : Set S.X} (he : FrozenBits W f A) : W.V.HasPointHeightWitnesses A := by
  obtain ⟨H,hH,hb⟩ := P.bits_of_frozen h he
  exact ⟨H,hH,hb.mono fun _ h Y hY hk _ hx _ => ⟨Y,hx,le_rfl,h Y hY hk⟩⟩

theorem Presentation.finite_of_defect_le_one (P : Presentation W (values f)) (h : ArithmeticParameters hS f)
    {g : S.X → D.X} (hg : S.M.RegularInCharts D.M g) (hi : Function.Injective (fun x => (g x,values f x)))
    {Y : Subvariety S.X} (hY : Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X))
    (hd : sdim (whole D.X) + W.V.data.a Y ≤ sdim Y + 1)
    (hj : W.V.HasDropJetPatches (Y : Set S.X)) (he : S.MotionEscapeTest W.V (Y : Set S.X)) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite :=
  (finite_descent_of_displaced_jets hS hY hj (P.optimalHeightBound_of_defect_le_one h hg hi hY hd).pointHeightWitnesses he).1

theorem regularParametersFinite_of_frozen
    (h : ∀ k, let S := origin.power line k
      let W := origin.joint line standard k
      ∀ A, Chow.DefinedOverAlgebraics S.M.chow A → W.V.HasDropJetPatches A ∧ S.MotionEscapeTest W.V A ∧
        FrozenBits W (externalMap origin line axis k) A) : RegularParametersFinite := by
  apply regularParametersFinite_iff_defined.mpr
  intro k A hA
  obtain ⟨hj,he,hf⟩ := h k A hA
  exact finite_descent_of_displaced_jets (origin.power_stable line origin_stable stable_line k) hA hj
    ((presentation_standard.power origin line k).witnesses_of_frozen (arithmetic_axis.power origin line origin_stable k) hf) he

end
end ZilberPink.Legendre.IsogenyHeight
