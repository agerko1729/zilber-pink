import ZilberPink.AAWObstruction
import ZilberPink.FlagDerivativeBound

/-!
# Algebraic flags in the ordinary frame chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace Variation.MarkedGraph

variable {V : Variation M r} {Y : Subvariety X} (q : V.MarkedGraph Y)
  {a : Vec m} {C : Specialization.Chart a q.t}

/-- Regularity over the algebraic numbers forces the marked filtration
to stay in the central flag if the latter has an algebraic basis. -/
theorem columns_of_algebraic_flag (D : DeRhamComparison C.g q.Ψ (q.S ∘ q.p))
    {B : Mat r} (hB : B.det ≠ 0) (h : ∀ i j, IsAlgebraic ℚ (B i j))
    (he : ∀ p, step V.label (q.S 0) p = step V.label B p) :
    ∀ᶠ t in 𝓝 0, ∀ j, (fun i => q.flagFrame t i j) ∈ step V.label B (V.label j) := by
  have hb (i j : Fin r) : RegularOverAlgebraics C.g (fun _ => B i j) := by
    let v : algebraicClosure ℚ ℂ := ⟨_,mem_algebraicClosure_iff.mpr (h i j)⟩
    convert RegularOverAlgebraics.polynomial (z := C.g) (MvPolynomial.C v) using 1
    ext t
    rw [MvPolynomial.eval₂_C]
    rfl
  have hd : ∀ i j, RegularOverAlgebraics C.g (fun t => q.flagFrame t i j) :=
    D.regular_flag C.analytic.continuousAt (by simp [q.identity])
  have hi := RegularOverAlgebraics.matrix_inv (A := fun _ => B) hb C.analytic.continuousAt hB
  have hh (i j : Fin r) : RegularOverAlgebraics C.g (fun t => (B⁻¹ * q.flagFrame t) i j) :=
    RegularOverAlgebraics.matrix_mul (A := fun _ => B⁻¹) hi hd i j
  have hu := isUnit_iff_ne_zero.mpr hB
  have hf : q.flagFrame 0 = q.S 0 := by simp [flagFrame,q.center,q.identity]
  have hz (i j : Fin r) : ∀ᶠ t in 𝓝 0, ¬ V.label j ≤ V.label i → (B⁻¹ * q.flagFrame t) i j = 0 := by
    by_cases ho : V.label j ≤ V.label i
    · exact .of_forall fun _ hn => (hn ho).elim
    have hm := column_mem_step V.label (q.S 0) j
    rw [he] at hm
    have hl : (B⁻¹ * q.flagFrame 0) i j = 0 := by
      rw [hf]
      exact (mem_step_iff _ _ hu _ _).mp hm i ho
    exact ((hh i j).eventually_zero C.relations hl).mono fun _ ht _ => ht
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hz i))] with t ht j
  exact (mem_step_iff _ _ hu _ _).mpr fun i => ht i j

/-- If the original filtration also stays constant, the tangent of
the marking lies in its parabolic algebra. -/
theorem tangent_le_of_algebraic_flag (D : DeRhamComparison C.g q.Ψ (q.S ∘ q.p))
    {B : Mat r} (hB : B.det ≠ 0) (h : ∀ i j, IsAlgebraic ℚ (B i j))
    (he : ∀ᶠ t in 𝓝 0, ∀ k, step V.label (q.S (q.p t)) k = step V.label B k) :
    (tangentMap q.Ψ).range ≤ parabolicSpace V.label B := by
  let F := q.S ∘ q.p
  have ha (i j) : AnalyticAt ℂ (fun t => F t i j) 0 :=
    (q.frame.analytic i j).comp_of_eq q.holomorphic q.center
  have hf : F 0 = q.S 0 := by simp [F,q.center]
  have h₀ : (F 0).det ≠ 0 := hf.symm ▸ q.frame.flags.self_of_nhds.1
  have hp : ∀ k, step V.label (F 0) k = step V.label B k := he.self_of_nhds
  have hz := q.columns_of_algebraic_flag D hB h (hf ▸ hp)
  rw [← parabolicSpace_eq_of_step_eq hp]
  rintro _ ⟨v,rfl⟩
  have hv : frameDerivative F v - tangent q.Ψ v ∈ parabolicSpace V.label (F 0) := by
    apply frameDerivative_sub_mem_parabolic ha h₀ q.marking q.identity _ v
    filter_upwards [hz] with t ht i j hij
    rw [Matrix.mul_inv_rev,mul_assoc]
    have hm := ht j
    rw [← hp] at hm
    exact (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr h₀) _ _).mp hm i hij.not_ge
  have hw : frameDerivative F v - tangent (fun _ : Vec q.t => (1 : Mat r)) v ∈
      parabolicSpace V.label (F 0) := by
    apply frameDerivative_sub_mem_parabolic (A := fun _ => 1) ha h₀ (fun _ _ => analyticAt_const) rfl _ v
    filter_upwards [he] with t ht i j hij
    simp only [one_mul]
    have hm := column_mem_step V.label (q.S (q.p t)) j
    rw [ht,← hp] at hm
    exact (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr h₀) _ _).mp hm i hij.not_ge
  have ho : tangent (fun _ : Vec q.t => (1 : Mat r)) v = 0 := by ext i j; simp [tangent]
  change tangent q.Ψ v ∈ _
  simpa only [ho,sub_zero,sub_sub_cancel] using (parabolicSpace _ _).sub_mem hw hv

end Variation.MarkedGraph

end
end ZilberPink.Coordinates
