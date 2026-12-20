import ZilberPink.ArithmeticRetractCount
import ZilberPink.ArithmeticRetractGrowth
import ZilberPink.HiggsScalarFiltered

/-!
# Unfiltered arithmetic descent through a horizontal retract

No decomposition over the field of algebraic numbers is required.
The argument compares conjugates through their common ambient system.
-/

namespace ZilberPink.Fuchsian.Retract

open Matrix Filter Coordinates FilteredLine AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat s}
    {U : ℂ → Rect s r} {V : ℂ → Rect r s} {W : Variation (model P) r}

private theorem zero_upper (M : Mat r) : FilteredLine.upper (fun _ => 0) M :=
  fun _ _ he => (lt_irrefl _ he).elim

theorem of_regular (E : Realization W A) (ha : LogarithmicEnds P A) (hb : Equivariant P B)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hu : Horizontal P A B U) (hv : Horizontal P B A V)
    (hu' : Regular P U) (hv' : Regular P V) (hi : ∀ t ∉ P, V t * U t = 1) : ArithmeticConnection W := by
  let D : FilteredLine.Data r := fun _ => A
  have hr : RationalInParameter P D := fun _ => E.regular_of_logarithmicEnds ha
  have hc (σ : ArithmeticAut) (t) (ht : t ∉ P) : conjugate σ B t = B t := by
    rw [conjugate,← hb σ _ (off_arithmetic hp σ.symm ht),σ.apply_symm_apply]
  have h₁ (σ : ArithmeticAut) : Horizontal P (conjugate σ A) B (acted σ U) := by
    intro t ht
    simpa only [hc σ t ht] using horizontal_acted hu hu' hp σ t ht
  have h₂ (σ : ArithmeticAut) : Horizontal P B (conjugate σ A) (acted σ V) := by
    intro t ht
    simpa only [hc σ t ht] using horizontal_acted hv hv' hp σ t ht
  have h₃ (σ : ArithmeticAut) (t) (ht : t ∉ P) : AnalyticAt ℂ (conjugate σ A) t := by
    have h : RationalInParameter P (act D σ) := fun i => (hr i).conjugated hp σ
    exact h.analytic none ht
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space P))
  let z := coord x
  have hz : z ∉ P := coord_notMem x
  have h₄ (σ : ArithmeticAut) : acted σ V z * acted σ U z = 1 := by
    rw [acted,acted,← Matrix.map_mul,hi _ (off_arithmetic hp σ.symm hz)]
    exact map_one σ.toRingHom.mapMatrix
  obtain ⟨J,hJ,hj⟩ := countable_comparisons (fun σ => acted σ U z) (fun σ => acted σ V z) h₄
  have hs : CountableOrbit P (fun _ => 0) (vectorData D) := by
    refine ⟨(fun σ => vectorData (act D σ)) '' J,hJ.image _,fun σ => ?_⟩
    obtain ⟨τ,hτ,hc⟩ := hj σ
    refine ⟨_,Set.mem_image_of_mem _ hτ,?_⟩
    rw [← vectorData_act]
    have hk := comp (h₂ σ) (h₁ τ)
    have he : VectorIso P (fun _ => 0) (conjugate τ A) (conjugate σ A) :=
      ⟨_,hk,det_ne hk (h₃ τ) (h₃ σ) hz hc,fun _ _ => zero_upper _⟩
    exact he.vectorData (A := act D τ) (B := act D σ)
      (E.conjugate_logarithmicEnds ha hp τ) (E.conjugate_logarithmicEnds ha hp σ)
  obtain ⟨T,ht,hT⟩ := hs.model hp hr.vectorData
  have hh := hT.logarithmic ha
  obtain ⟨F,G,hf,hg,he⟩ := hT
  have hF (t) (ht : t ∉ P) : (F t).det ≠ 0 := det_ne_zero_of_right_inverse (he t ht).2
  exact ⟨T none,ht none,hh,⟨reframe (A := vectorData D) E hf hF⟩⟩

theorem of_logarithmic (E : Realization W A) (ha : LogarithmicEnds P A) (hl : LogarithmicEnds P B)
    (hb : Equivariant P B) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hu : Horizontal P A B U) (hv : Horizontal P B A V) (hi : ∀ t ∉ P, V t * U t = 1) :
    ArithmeticConnection W :=
  of_regular E ha hb hp hu hv (regular hu ha hl) (regular hv hl ha) hi

end
end ZilberPink.Fuchsian.Retract
