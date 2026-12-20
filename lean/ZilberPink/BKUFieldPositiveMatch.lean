import ZilberPink.BKUFieldMatching

/-!
# Exact matching for arithmetic coordinates of one horizontal column

If the transported column is regular over the arithmetic base
coordinates, every nearby coherent conjugate matches exactly.
No regularity of the other columns is required.
-/

namespace ZilberPink.Coordinates

open Filter Function
open scoped Topology
noncomputable section

variable {m n r : ℕ} {z : Vec m → Vec n} {f : Vec m → ℂ}

theorem RegularOverAlgebraics.conjugate_near (h : RegularOverAlgebraics z f) :
    ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, z t = σ ∘ z 0 → f t = σ (f 0) := by
  obtain ⟨p, q, hp⟩ := h
  filter_upwards [hp] with t ht σ he
  rw [ht.2, hp.self_of_nhds.2, he, map_div₀]
  exact congrArg₂ (· / ·) (GaugeDescent.value_act (z 0) p σ) (GaugeDescent.value_act (z 0) q σ)

namespace Variation.ArithmeticPatch

variable {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X]
    {M : ProjectiveModel X n} {hM : M.StableOverAlgebraics}
    {x : X} {L : M.ImmersedPlot (whole X) x m} {V : Variation M r}
    (D : V.ArithmeticPatch L) (P : ProjectiveModel.FieldProjection hM L) {u : Vec r}

/-- Every nearby conjugate of the base and every automorphism over it
transport the column exactly, without any scalar adjustment. -/
def AllConjugatesMatch (u : Vec r) : Prop :=
  ∀ᶠ t in 𝓝 0, ∀ σ : ArithmeticAut, P.C.g t = σ ∘ P.C.g 0 →
    D.transported P u t = σ ∘ D.transported P u 0

theorem allConjugatesMatch_of_regular (h : CovariantRow.Regular P.C (D.transported P u)) :
    D.AllConjugatesMatch P u := by
  filter_upwards [eventually_all.mpr fun i => (h i).conjugate_near] with t ht σ he
  exact funext fun i => ht i σ he

variable {D P}

theorem AllConjugatesMatch.firstOrderMatch (h : D.AllConjugatesMatch P u) :
    D.FirstOrderMatch P u := by
  intro ε hε
  filter_upwards [h] with t ht he
  obtain ⟨σ, hσ⟩ := he
  refine ⟨σ, hσ, 1, ?_⟩
  rw [one_smul, ht σ hσ, dist_self]
  exact mul_nonneg hε.le dist_nonneg

theorem AllConjugatesMatch.parallel (h : D.AllConjugatesMatch P u) :
    FieldTransport.Parallel P.C (D.c ∘ P.f) u := by
  let o := FieldTransport.origin (M.chart L.j x) (D.c ∘ P.f) u
  have hs : Tendsto Prod.fst (𝓝 ((0 : Vec P.d), o)) (𝓝 0) := continuous_fst.tendsto _
  have hi := (analytic_det_frame D.analytic).continuousAt.eventually_ne D.invertible
  filter_upwards [hs.eventually h, (P.tendsto.comp hs).eventually hi]
    with z ht hd he
  obtain ⟨hb, σ, hσ⟩ := he
  have hbase : P.C.g z.1 = σ ∘ P.C.g 0 := by
    rw [hb, hσ, P.C.center]
    ext i
    simp only [Function.comp_apply, FieldTransport.origin, Fin.append_left]
  have hcol : z.2 ∘ Fin.natAdd n = D.transported P u z.1 := by
    rw [ht σ hbase, hσ]
    ext i
    simp only [Function.comp_apply, FieldTransport.origin, Fin.append_right]
    rfl
  change (D.c (P.f z.1)).det ≠ 0 at hd
  rw [FieldTransport.back, hcol]
  change (D.c (P.f z.1))⁻¹.mulVec ((D.c (P.f z.1)).mulVec u) = u
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

theorem AllConjugatesMatch.firstOrderReal (h : D.AllConjugatesMatch P u) (hu : star u = u) : D.FirstOrderReal P u :=
  h.parallel.firstOrderReal hu

variable (D P)

theorem firstOrderMatch_of_regular (h : CovariantRow.Regular P.C (D.transported P u)) :
    D.FirstOrderMatch P u := (D.allConjugatesMatch_of_regular P h).firstOrderMatch

theorem parallel_of_regular (h : CovariantRow.Regular P.C (D.transported P u)) :
    FieldTransport.Parallel P.C (D.c ∘ P.f) u := (D.allConjugatesMatch_of_regular P h).parallel

end Variation.ArithmeticPatch
end
end ZilberPink.Coordinates
