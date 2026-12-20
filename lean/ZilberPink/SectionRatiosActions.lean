import ZilberPink.SectionRatiosColumns

/-!
# Copy actions and algebraic changes of frame
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix OrbitDescent
noncomputable section

variable {μ I : Type} [Fintype I] {A B : Matrix I I ℂ}

theorem copy_mul (A B : Matrix I I ℂ) :
    copyAction μ (A*B) = (copyAction μ A).comp (copyAction μ B) := by
  apply LinearMap.ext
  intro x
  funext ⟨j,i⟩
  exact (congrFun (mulVec_mulVec (fun t => x (j,t)) A B) i).symm

variable [DecidableEq I]

theorem copy_one : copyAction μ (1 : Matrix I I ℂ) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext ⟨j,i⟩
  exact congrFun (one_mulVec (fun t => x (j,t))) i

variable [Fintype μ] {W : Submodule ℂ (μ × I → ℂ)}

theorem AlgebraicSpace.copy_inv (h : AlgebraicSpace W) (hd : A.det ≠ 0)
    (ha : ∀ i j, IsAlgebraic ℚ (A i j)) : AlgebraicSpace (W.map (copyAction μ A⁻¹)) := by
  apply (algebraicSpace_iff _).mpr
  rintro σ _ ⟨w,hw,rfl⟩
  refine ⟨σ ∘ w,(algebraicSpace_iff _).mp h σ w hw,?_⟩
  apply copyAction_injective hd
  have he (x : μ × I → ℂ) : copyAction μ A (copyAction μ A⁻¹ x) = x := by
    rw [← LinearMap.comp_apply,← copy_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),copy_one]
    rfl
  have hc (x : μ × I → ℂ) : copyAction μ A (σ ∘ x) = σ ∘ copyAction μ A x := by
    funext ⟨j,i⟩
    change (∑ k, A i k * σ (x (j,k))) = σ (∑ k, A i k * x (j,k))
    simp only [map_sum,map_mul,σ.fix (ha _ _)]
  rw [hc,he,he]

variable (R : I → I → Prop)

def support (i : I) : Submodule ℂ (μ × I → ℂ) where
  carrier := {v | ∀ k j, R i j → v (k,j) = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hv hw k j hj => by rw [Pi.add_apply,hv k j hj,hw k j hj,add_zero]
  smul_mem' := fun c _ hv k j hj => by rw [Pi.smul_apply,hv k j hj,smul_zero]

def diagram (W : Submodule ℂ (μ × I → ℂ)) (i : Option I) : Submodule ℂ (μ × I → ℂ) :=
  i.elim W (support R)

omit [DecidableEq I] in
theorem support_algebraic (i : I) : AlgebraicSpace (support (μ := μ) R i) := by
  apply (algebraicSpace_iff _).mpr
  exact fun σ v hv k j hj => (congrArg σ (hv k j hj)).trans (map_zero σ)

theorem exists_adapted_of_ratios (hr : ∀ i, ¬ R i i) (e : I → μ)
    (h : PluckerRatios (diagram R W)) :
    ∃ A : Matrix I I ℂ, A.det ≠ 0 ∧ (∀ i j, R i j → A j i = 0) ∧
      AlgebraicSpace (W.map (copyAction μ A⁻¹)) := by
  obtain ⟨B,hB,ha⟩ := (ratios_iff_algebraicSpace _).mp h
  let p (i : I) : (μ × I → ℂ) →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun j => LinearMap.proj (e i,j)
  let U (i : I) := ((support R i).map (copyAction μ B)).map (p i)
  have hu (i : I) : AlgebraicSpace (U i) := by
    apply (algebraicSpace_iff _).mpr
    rintro σ v ⟨w,hw,rfl⟩
    exact ⟨_,(algebraicSpace_iff _).mp (ha (some i)) σ w hw,rfl⟩
  have hc (i : I) : B.col i ∈ U i := by
    let v : μ × I → ℂ := fun j => (Pi.single i 1 : I → ℂ) j.2
    have hv : v ∈ support R i := by
      intro k j hj
      have hn : i ≠ j := fun hh => hr i (hh.symm ▸ hj)
      simp [v,hn]
    exact ⟨_,⟨v,hv,rfl⟩,mulVec_single_one B i⟩
  obtain ⟨C,hC,hm,he⟩ := AlgebraicSpace.exists_basis hu hB hc
  have hn := isUnit_iff_ne_zero.mpr hB
  refine ⟨B⁻¹*C,by rw [det_mul]; exact mul_ne_zero (B.isUnit_nonsing_inv_det hn).ne_zero hC,?_,?_⟩
  · intro i j hij
    obtain ⟨_,⟨v,hv,rfl⟩,ht⟩ := hm i
    change B.mulVec (p i v) = C.col i at ht
    change B⁻¹.mulVec (C.col i) j = 0
    rw [← ht,mulVec_mulVec,nonsing_inv_mul _ hn,one_mulVec]
    exact hv (e i) j hij
  rw [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ hn,copy_mul,Submodule.map_comp]
  exact (ha none).copy_inv hC he

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
