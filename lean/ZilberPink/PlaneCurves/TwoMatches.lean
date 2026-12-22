import ZilberPink.PlaneCurves.Transport
import ZilberPink.PlaneCurves.PoleLimits
import ZilberPink.ModularCurves.Ordinary

/-!
# Two matches with incompatible CM limits

In a triple the second match may share a slot with the first.
The first match clears the finite places. The second match controls
all the complex places.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp ConjugateCount ModelObj IncidenceCount
open Precision.LineApprox CM.PoleLimits
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i j u v : Fin k}

/-- At poles of the i-th invariant, j has integral limits, and
the CM limits of u and v belong to disjoint Hecke classes. -/
def SeparatedLimits (Y : Subvariety (power k).X) (i j u v : Fin k) : Prop :=
  ∃ H F G : Fiber, (∀ a, IsIntegral ℤ (H.a a)) ∧ Apart F G ∧
    ∀ x ∈ (Y : Set (power k).X),
      H.On (invariant x i) (invariant x j) ∧
      F.On (invariant x i) (invariant x u) ∧ G.On (invariant x i) (invariant x v)

theorem SeparatedLimits.log_height (h : SeparatedLimits Y i j u v)
    (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y i) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ (Y : Set (power k).X),
        relatedJ (invariant x i) (invariant x j) → relatedJ (invariant x u) (invariant x v) →
        IsAlgebraic ℚ (invariant x u) →
        ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : K), (s:ℂ) = invariant x i →
          absoluteHeight s ≤ M*(1+Real.log (Module.finrank ℚ K:ℝ)) := by
  obtain ⟨H,F,G,he,hf,hg⟩ := h
  obtain ⟨C,n,hC,hb⟩ := hf.height H he
  obtain ⟨A,b,hA,ha⟩ := curve_index_all hd hi u v
  obtain ⟨M,hM,hm⟩ := IsogenyHeight.absorb_target_height hA hC (b*n)
  refine ⟨M,hM,fun x hx hr hr' hu K _ s hs => ?_⟩
  obtain ⟨N,hN,he,he'⟩ := ha x hx hu hr' K s hs
  have ha := hg x hx
  rw [←hs] at hr ha
  have hp := hb K s ha.1 hr ha.2.1 ha.2.2 hN he
  have hd₁ : (1:ℝ) ≤ Module.finrank ℚ K := Nat.one_le_cast.mpr Module.finrank_pos
  have hs₁ : 0 ≤ absoluteHeight s := by unfold absoluteHeight;positivity
  have hN₁ : (1:ℝ) ≤ (N:ℝ)^n := one_le_pow₀ (Nat.one_le_cast.mpr hN)
  have hn' : (N:ℝ)^n ≤ (A*Module.finrank ℚ K*(2+0+absoluteHeight s))^(b*n) := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) (he'.trans ?_) _
    gcongr
    norm_num
  simpa only [add_zero] using hm _ 0 _ _ hd₁ le_rfl hs₁ (by positivity) hn'
    (by linarith [Real.log_nonneg hN₁])

theorem SeparatedLimits.finite (h : SeparatedLimits Y i j u v)
    (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y i) (hij : i ≠ j)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hr : (TriangleCusp.joint k).V.data.a Y = k) :
    {x ∈ matchedLoss Y i j | relatedJ (invariant x u) (invariant x v)}.Finite := by
  obtain ⟨M,hM,hb⟩ := h.log_height hd hi
  apply (finite_invariant_below hd ha hi M 1).subset
  rintro x ⟨⟨hx,hy⟩,hz⟩
  have hh := algebraic_of_match hd ha hr hij hx.1 hy
  let a := invariant x i
  let K := IntermediateField.adjoin ℚ {a}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional (hh i).isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ K
  let t : K := ⟨a,IntermediateField.mem_adjoin_simple_self ℚ a⟩
  have h₁ := hb x hx.1 hy hz (hh u) K t rfl
  have h₂ : absoluteHeight t ≤ M*((minpoly ℚ a).natDegree:ℝ)^1 := by
    rw [pow_one,←IntermediateField.adjoin.finrank (hh i).isIntegral]
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ hM)
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Module.finrank_pos (R:=ℚ) (M:=K)) : (0:ℝ)<Module.finrank ℚ K)]
  exact ⟨hx,hh i,height_of_field K t rfl h₂⟩

theorem finite_triples_of_limits {Y : Subvariety (power 3).X} (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power 3).M.chow (Y : Set (power 3).X))
    (hr : (TriangleCusp.joint 3).V.data.a Y = 3) {i j l : Fin 3} (hi : ¬ConstantSlot Y i)
    (hij : i ≠ j) (h : SeparatedLimits Y i j j l) : (ordinaryTriples Y).Finite := by
  apply (h.finite hd hi hij ha hr).subset
  exact fun x hx => ⟨⟨ordinaryTriples_subset hd hr hx,hx.2.2 i j⟩,hx.2.2 j l⟩

theorem finite_pairs_of_limits {Y : Subvariety (power 4).X} (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X))
    (hr : (TriangleCusp.joint 4).V.data.a Y = 4) (hi : ¬ConstantSlot Y 0)
    (h : SeparatedLimits Y 0 1 2 3) : (coincidences Y).Finite := by
  apply (h.finite hd hi (by decide) ha hr).subset
  rintro x ⟨hx,he⟩
  refine ⟨⟨⟨hx,?_⟩,(matched_iff x 0 1).mp he.1⟩,(matched_iff x 2 3).mp he.2⟩
  rw [Variation.source_defect_sdim,hr,rank_ordinary]
  have := he.rank
  omega

end
end ZilberPink.Legendre.ModularValuation
