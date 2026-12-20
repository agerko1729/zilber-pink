import ZilberPink.BKUFieldAlgebraic

/-!
# Vertical tangents at a relatively algebraic column

A field derivation fixing the base tuple kills every element
algebraic over the generated field. Thus arithmetic tangents
of the extended tuple are determined by their base coordinates.
-/

namespace ZilberPink

open Coordinates Set Filter
open scoped Topology
noncomputable section

namespace ArithmeticDerivation

theorem kills_relative {n : ℕ} {w : Vec n} (δ : ArithmeticDerivation)
    (hw : ∀ i, δ (w i) = 0) {x : ℂ}
    (hx : IsAlgebraic (IntermediateField.adjoin (algebraicClosure ℚ ℂ) (range w)) x) :
    δ x = 0 := by
  let K := IntermediateField.adjoin (algebraicClosure ℚ ℂ) (range w)
  have hz (a : K) : δ (algebraMap K ℂ a) = 0 := by
    refine IntermediateField.adjoin_induction (algebraicClosure ℚ ℂ) (p := fun t _ => δ t = 0)
      ?_ δ.map_algebraMap ?_ ?_ ?_ a.property
    · rintro _ ⟨i,rfl⟩
      exact hw i
    · intro a b _ _ ha hb
      rw [map_add,ha,hb,add_zero]
    · intro a _ ha
      rw [δ.leibniz_inv,ha,smul_zero]
    · intro a b _ _ ha hb
      rw [δ.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  let L : ℂ →ₗ[K] ℂ :=
    { toFun := δ
      map_add' := map_add δ
      map_smul' := by
        intro a b
        change δ (a • b) = a • δ b
        rw [Algebra.smul_def,Algebra.smul_def,δ.leibniz,hz,smul_zero,add_zero,smul_eq_mul] }
  let D : Derivation K ℂ ℂ := Derivation.mk' L δ.leibniz
  have hp : (minpoly K x).Separable := (minpoly.irreducible hx.isIntegral).separable
  have he := D.map_aeval (minpoly K x) x
  rw [minpoly.aeval,map_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (hp.aeval_derivative_ne_zero (minpoly.aeval K x))

end ArithmeticDerivation

namespace Coordinates.FieldTransport

open Specialization

variable {n d m r : ℕ} {w : Vec n} {b : Vec r}

theorem project_injective_of_algebraic
    (hb : ∀ j, IsAlgebraic (IntermediateField.adjoin (algebraicClosure ℚ ℂ) (range w)) (b j)) :
    InjOn (fun v : Vec (n+r) => v ∘ Fin.castAdd r) (relationTangent (Fin.append w b) : Set (Vec (n+r))) := by
  intro v hv t ht he
  have h := (relationTangent (Fin.append w b)).sub_mem hv ht
  rw [←ArithmeticDerivation.range_evaluate] at h
  obtain ⟨δ,hδ⟩ := h
  change δ ∘ Fin.append w b = v - t at hδ
  have hw (j) : δ (w j) = 0 := by
    have hj := congrFun hδ (Fin.castAdd r j)
    simpa only [Function.comp_apply,Fin.append_left,Pi.sub_apply,
      show v (Fin.castAdd r j) = t (Fin.castAdd r j) from congrFun he j,sub_self] using hj
  apply sub_eq_zero.mp
  rw [←hδ]
  funext j
  induction j using Fin.addCases with
  | left j => simpa only [Function.comp_apply,Fin.append_left,Pi.zero_apply] using hw j
  | right j => simpa only [Function.comp_apply,Fin.append_right,Pi.zero_apply] using δ.kills_relative hw (hb j)

variable {A : Vec d → Mat r} {u : Vec r} {C : Chart w d} {p : Vec m → Vec d}

/-- Over a relatively algebraic column, the center and differential
of the horizontal tuple agree with those of the extended chart. -/
theorem differential_of_horizontal (F : Chart (origin w A u) m)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0)
    (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = 0)
    (he : C.g ∘ p =ᶠ[𝓝 0] fun t => F.g t ∘ Fin.castAdd r)
    (hb : ∀ j, IsAlgebraic (IntermediateField.adjoin (algebraicClosure ℚ ℂ) (range w)) ((A 0).mulVec u j))
    (hh : ∀ v, fderiv ℂ (tuple C A u) 0 v ∈ relationTangent (origin w A u)) :
    fderiv ℂ (tuple C A u ∘ p) 0 = fderiv ℂ F.g 0 := by
  let T := tuple C A u
  have ht : AnalyticAt ℂ T 0 := Segre.analyticAt_append C.analytic (CovariantRow.analytic_column ha u)
  let L := Precision.Locus.selectMap (Fin.castAdd r : Fin n → Fin (n+r))
  have hl : L ∘ (T ∘ p) =ᶠ[𝓝 0] L ∘ F.g := by
    filter_upwards [he] with t he
    ext j
    exact (Fin.append_left _ _ j).trans (congrFun he j)
  have hdiff := hl.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ L.differentiableAt (ht.comp_of_eq hp h₀).differentiableAt,
    fderiv_comp _ L.differentiableAt F.analytic.differentiableAt,L.fderiv,L.fderiv] at hdiff
  apply ContinuousLinearMap.ext
  intro v
  have hT : fderiv ℂ (T ∘ p) 0 v ∈ relationTangent (origin w A u) := by
    rw [fderiv_comp 0 (h₀.symm ▸ ht.differentiableAt) hp.differentiableAt,h₀]
    exact hh (fderiv ℂ p 0 v)
  have hF : fderiv ℂ F.g 0 v ∈ relationTangent (origin w A u) := by
    rw [←F.tangent_range]
    exact ⟨v,rfl⟩
  exact project_injective_of_algebraic hb hT hF (DFunLike.congr_fun hdiff v)

end Coordinates.FieldTransport
end
end ZilberPink
