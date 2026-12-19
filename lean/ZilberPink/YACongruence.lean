import ZilberPink.YADisplacement
import ZilberPink.YAStabilizer
import ZilberPink.YYMarkedGate

/-!
# Eventual congruence for continuous pointed systems

The geometric source of the groups, the arithmetic returns and the
transport upper bound are external here. Normalization, the two
extra digits, and the index of the tuple stabilizer are computed.
-/

namespace ZilberPink.Trace.Markings
open Filter Entropy
noncomputable section

variable {W F H D T Γ I : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
  [Fintype D] [DecidableEq D] [Fintype H] [Fintype T] (M : Markings W F H D T Γ)
  {G : I → Type*} [∀ i, Group (G i)] (p : ∀ i, G i →* M.kernel) (x : M.State)

theorem eventual_congruence_of_gateEntropy (l : Filter I)
    (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0)
    (hint : ∀ a ∈ tests M.u M.w, ∃ c : ℤ, coefficient (M.ordinary x) M.e a = c)
    (s q : I → ℕ) (r : I → ℝ) (hr : Tendsto r l atTop) (δ : ℝ) (hδ : 0 < δ)
    (hlarge : ∀ᶠ i in l, 1 ≤ s i ∧ δ * r i ≤ (s i : ℝ))
    (hgate :
      let c := (gram (M.ordinary x) M.w M.b).det.valuation
      let L := Fintype.card H * Fintype.card D ^ 2 + Fintype.card D
      ∀ a ∈ tests M.u M.w, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ (g : G i) (t : ℕ),
        1 ≤ s i → s i ≤ t → t ≤ max (s i) (q i) + c →
        coefficient (M.ordinary (p i g • x)) M.e a ≠ coefficient (M.ordinary x) M.e a →
        (coefficient (M.ordinary (p i g • x)) M.e a - coefficient (M.ordinary x) M.e a).valuation = t →
        (M.stabilizer (p i) x (t + s i)).index ≤ 2 ^ (L * (c + 2 * s i)) →
        2 * gateEntropy (markedGate (M.ordinary (p i g • x)) a t (s i)) ≤
          (s i : ℝ) * Real.log 2 + ε * r i) :
    ∀ᶠ i in l, ∀ g : G i, M.level (q i) (p i g • x) = M.level (q i) x := by
  letI (i : I) : MulAction (G i) M.State := MulAction.compHom M.State (p i)
  have h := Trace.eventual_congruence_of_gateEntropy (G := G) (X := M.ordinary) (z := x)
    l M.generates (fun i g => M.ordinary_normalized (p i g • x)) hd
    (fun i g => M.agree_four (p i g) x) (fun i g => M.displacement (p i g)) hint s q r hr δ hδ hlarge
    (by
      dsimp only
      intro a ha ε hε
      filter_upwards [hgate a ha ε hε] with i hi g t hs ht hu hne hval hsize
      apply hi g t hs ht hu hne hval
      rw [M.stabilizer_index]
      exact hsize)
  exact h.mono fun i hi g => M.level_eq_iff.mpr (hi g).1

omit [Fintype H] in
theorem level_coefficient (m : ℕ) (a : F) :
    coefficient (M.level m x) M.e a = red m (coefficient x.full M.e a) :=
  ((red m).map_vecMul _ _ _).symm

omit [Fintype H] in
/-- Unbounded precision on one fixed finite-index subgroup suffices.
The orbit on the whole acting group is taken by inverse substitution. -/
theorem finite_orbit_of_precision (S : Subgroup Γ) [S.FiniteIndex] (hS : S ≤ M.kernel)
    (h : ∀ n, ∃ m ≥ n, ∀ g : S, M.level m ((⟨g.val,hS g.property⟩ : M.kernel) • x) =
      M.level m x) :
    (Set.range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite := by
  let χ := coefficient x.full M.e
  letI : MulAction Γ (F → ℤ_[2]) :=
    { smul := fun g f => f ∘ M.α g⁻¹
      one_smul := by
        intro f
        funext a
        change f (M.α (1 : Γ)⁻¹ a) = f a
        rw [inv_one, map_one]
        rfl
      mul_smul := by
        intro g k f
        funext a
        change f (M.α (g*k)⁻¹ a) = f (M.α k⁻¹ (M.α g⁻¹ a))
        rw [mul_inv_rev, map_mul]
        rfl }
  have hs : S ≤ MulAction.stabilizer Γ χ := by
    intro g hg
    let u : M.kernel := ⟨g,hS hg⟩
    change χ ∘ M.α g⁻¹ = χ
    funext a
    change coefficient x.full M.e (M.α (u : Γ)⁻¹ a) = coefficient x.full M.e a
    rw [← M.coefficient_smul]
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨m,hm,he⟩ := h n
    apply lower_precision hm
    rw [← M.level_coefficient, ← M.level_coefficient]
    exact congrArg (fun z => coefficient z M.e a) (he ⟨g,hg⟩)
  haveI : (MulAction.stabilizer Γ χ).FiniteIndex := Subgroup.finiteIndex_of_le hs
  haveI : Finite (MulAction.orbit Γ χ) :=
    Finite.of_injective _ (MulAction.orbitEquivQuotientStabilizer Γ χ).injective
  exact Set.toFinite (MulAction.orbit Γ χ)

end
end ZilberPink.Trace.Markings
