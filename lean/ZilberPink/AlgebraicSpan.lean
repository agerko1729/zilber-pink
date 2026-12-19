import ZilberPink.ArithmeticAutomorphism

/-!
# Algebraic vectors in a complex subspace with finite orbit

A vector of minimal support, normalized at a nonzero coordinate, is
unique in its support and normalization. Its images are determined
by the conjugate subspace, so each coordinate has finite orbit.
Elimination expresses every vector as a combination of such vectors.
-/

namespace ZilberPink

variable {I : Type}

private def SupportedOn (S : Finset I) (v : I → ℂ) : Prop :=
  ∀ i, i ∉ S → v i = 0

private theorem SupportedOn.erase [DecidableEq I] {v : I → ℂ} {S : Finset I}
    (h : SupportedOn S v) {i} (he : v i = 0) : SupportedOn (S.erase i) v := by
  intro j hj
  by_cases e : j = i
  · exact e ▸ he
  · exact h j (fun hj' => hj (Finset.mem_erase.mpr ⟨e, hj'⟩))

private theorem finite_range_of_factors {A B C : Type} (f : A → B) (g : A → C)
    (hg : (Set.range g).Finite) (hf : ∀ a b, g a = g b → f a = f b) :
    (Set.range f).Finite := by
  have : Finite (Set.range g) := hg.to_subtype
  choose T hT using fun y : Set.range g => y.property
  refine (Set.finite_range (fun y => f (T y))).subset ?_
  rintro _ ⟨a, rfl⟩
  let y : Set.range g := ⟨g a, a, rfl⟩
  exact ⟨y, hf _ _ (hT y)⟩

private theorem span_of_normalized [Finite I] (U : Submodule ℂ (I → ℂ)) (p : (I → ℂ) → Prop)
    (hp : ∀ S i u, u ∈ U → SupportedOn S u → u i = 1 →
      (¬ ∃ w ∈ U, SupportedOn S w ∧ w i = 0 ∧ w ≠ 0) → p u) :
    Submodule.span ℂ {v | v ∈ U ∧ p v} = U := by
  classical
  letI := Fintype.ofFinite I
  let W := Submodule.span ℂ {v | v ∈ U ∧ p v}
  have h (S : Finset I) : ∀ v ∈ U, SupportedOn S v → v ∈ W := by
    induction S using Finset.strongInduction with
    | H S ih =>
      intro v hv hs
      by_cases hz : v = 0
      · rw [hz]
        exact W.zero_mem
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra! he
        exact hz (funext he)
      have hm : i ∈ S := by by_contra hn; exact hi (hs i hn)
      by_cases hw : ∃ w ∈ U, SupportedOn S w ∧ w i = 0 ∧ w ≠ 0
      · obtain ⟨w, hw, hws, hwi, hwne⟩ := hw
        have hwW := ih _ (Finset.erase_ssubset hm) w hw (hws.erase hwi)
        obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
          by_contra! he
          exact hwne (funext he)
        have hm' : j ∈ S := by by_contra hn; exact hj (hws j hn)
        let c := v j / w j
        let z := v - c • w
        have hzU : z ∈ U := U.sub_mem hv (U.smul_mem c hw)
        have hzs : SupportedOn S z := by
          intro l hl
          simp [z, hs l hl, hws l hl]
        have hzj : z j = 0 := by simp [z, c, hj]
        have hzW := ih _ (Finset.erase_ssubset hm') z hzU (hzs.erase hzj)
        simpa only [z, sub_add_cancel] using W.add_mem hzW (W.smul_mem c hwW)
      let u := (v i)⁻¹ • v
      have hu : u ∈ U := U.smul_mem _ hv
      have hus : SupportedOn S u := by
        intro j hj
        simp [u, hs j hj]
      have hui : u i = 1 := inv_mul_cancel₀ hi
      have ha := hp S i u hu hus hui hw
      have huW : u ∈ W := Submodule.subset_span ⟨hu, ha⟩
      simpa only [u, smul_smul, mul_inv_cancel₀ hi, one_smul] using W.smul_mem (v i) huW
  exact le_antisymm (Submodule.span_le.mpr (fun _ hv => hv.1))
    (fun v hv => h Finset.univ v hv (by simp [SupportedOn]))

theorem span_algebraic_of_finite_orbit [Finite I] (U : Submodule ℂ (I → ℂ))
    (hU : (Set.range (fun σ : ArithmeticAut =>
      (fun v : I → ℂ => σ ∘ v) '' (U : Set (I → ℂ)))).Finite) :
    Submodule.span ℂ {v | v ∈ U ∧ ∀ i, IsAlgebraic ℚ (v i)} = U := by
  classical
  apply span_of_normalized
  intro S i u hu hus hui hw j
  apply algebraic_of_finite_orbit
  apply finite_range_of_factors _ _ hU
  intro σ τ he
  have him : σ ∘ u ∈ (fun a : I → ℂ => τ ∘ a) '' (U : Set (I → ℂ)) := by
    rw [← he]
    exact ⟨u, hu, rfl⟩
  obtain ⟨b, hb, hbe⟩ := him
  have heq (l : I) : τ (b l) = σ (u l) := congrFun hbe l
  have hbi : b i = 1 := τ.injective (by rw [heq, hui, map_one, map_one])
  have hbs : SupportedOn S (b - u) := by
    intro l hl
    have hb0 : b l = 0 := τ.injective (by rw [heq, hus l hl, map_zero, map_zero])
    simp [hb0, hus l hl]
  have hbu : b = u := by
    by_contra hn
    exact hw ⟨b - u, U.sub_mem hb hu, hbs, by simp [hbi, hui], sub_ne_zero.mpr hn⟩
  rw [hbu] at heq
  exact (heq j).symm

/-- Invariant coefficient spaces are spanned by vectors with invariant coefficients. -/
theorem span_subgroup_fixed [Finite I] (U : Submodule ℂ (I → ℂ)) (B : Subgroup (ℂ ≃+* ℂ))
    (hU : ∀ σ ∈ B, ∀ v ∈ U, σ ∘ v ∈ U) :
    Submodule.span ℂ {v | v ∈ U ∧ ∀ σ ∈ B, σ ∘ v = v} = U := by
  apply span_of_normalized
  intro S i u hu hus hui hw σ hσ
  by_contra! h
  have hs : SupportedOn S (σ ∘ u - u) := by
    intro j hj
    simp [hus j hj]
  exact hw ⟨_, U.sub_mem (hU σ hσ u hu) hu, hs,by simp [hui],sub_ne_zero.mpr h⟩

end ZilberPink
