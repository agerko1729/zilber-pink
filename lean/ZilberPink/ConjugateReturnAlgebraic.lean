import ZilberPink.ConjugateReturnOne
import ZilberPink.HeightBox
import ZilberPink.ZKLoop

/-!
# A criterion using only algebraicity of ordinary monodromy

Each scalar conjugate may use its own complex marking. In this
marking the generator matrices must have algebraic entries, with
no common number field assumed across conjugates.
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Filter Coordinates FilteredLine AffineLine PathCover Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A B : ℂ → Mat r} {V : Variation (model P) r} {x : punctured P}
    {S : Set (Path x x)} (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (C : Realization V A)
    (ha : LogarithmicEnds P A) (hs : Generates S) (hf : S.Finite)

def AlgebraicMatrices (S : Set (Path x x)) (B : ℂ → Mat r) : Prop :=
  ∃ L : Mat r, L.det ≠ 0 ∧ ∀ γ ∈ S, ∀ i j, IsAlgebraic ℚ (returnMatrix B γ L i j)

theorem Matches.algebraic (h : Matches V S B) : AlgebraicMatrices S B := by
  obtain ⟨L,hL,he⟩ := h
  refine ⟨L,hL,fun γ hγ i j => ?_⟩
  obtain ⟨U,hU⟩ := V.loopMatrices_integral (classicalLine P) x (.fromPath (.mk γ))
  rw [he γ hγ,← hU]
  change IsAlgebraic ℚ (U i j : ℂ)
  simpa using isAlgebraic_algebraMap (A := ℂ) (U i j : ℚ)

include hp C ha hs hf in
theorem iff_algebraic : ArithmeticConnection V ↔ ∀ σ, AlgebraicMatrices S (conjugate σ A) := by
  constructor
  · exact fun h σ => ((iff_all hp C ha hs).mp h σ).algebraic
  intro h
  choose L hL hM using h
  let W : Set ℂ := {z | IsAlgebraic ℚ z}
  have hW : W.Countable := by
    apply (Set.countable_iUnion fun i => (HeightBox.scalars_finite i).countable).mono
    exact fun z hz => Set.mem_iUnion.mpr ((HeightBox.exists_scalars_iff z).mpr hz)
  letI := hW.to_subtype
  letI := hf.to_subtype
  let k (σ : ArithmeticAut) (γ : S) (i j : Fin r) : W :=
    ⟨returnMatrix (conjugate σ A) γ.val (L σ) i j,hM σ γ.val γ.property i j⟩
  choose f hk using fun t : Set.range k => t.property
  apply (model_iff C ha).mpr
  apply (arithmeticModel_iff_countable hp (data_regular (C.regular_of_logarithmicEnds ha))).mpr
  let g := fun t => data (conjugate (f t) A)
  refine ⟨Set.range g,Set.countable_range _,fun σ => ?_⟩
  let t : Set.range k := ⟨k σ,Set.mem_range_self _⟩
  let τ := f t
  refine ⟨g t,Set.mem_range_self _,?_⟩
  rw [data_act]
  apply (iso_iff (C.conjugate_logarithmicEnds ha hp τ) (C.conjugate_logarithmicEnds ha hp σ)).mpr
  have he (γ) (hγ : γ ∈ S) : returnMatrix (conjugate τ A) γ (L τ) = returnMatrix (conjugate σ A) γ (L σ) :=
    Matrix.ext fun i j => congrArg Subtype.val (congrFun (congrFun (congrFun (hk t) ⟨γ,hγ⟩) i) j)
  obtain ⟨F,hF,_,hd⟩ := (hs.return_eq_iff_comparison
    (conjugate_analytic hp C ha τ) (conjugate_analytic hp C ha σ) (hL τ) (hL σ)).mp he
  exact ⟨F,hF,hd⟩

end
end ZilberPink.Fuchsian.ConjugateReturn
