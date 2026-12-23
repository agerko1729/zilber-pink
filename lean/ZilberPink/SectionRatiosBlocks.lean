import ZilberPink.PeriodSectionJetsSpace
import ZilberPink.OPFrame
import ZilberPink.OPLinear
import ZilberPink.LineJetGerm

/-!
# A single ambient space for the labeled filtered fibers
-/

/-!
## Choosing bases in prescribed algebraic subspaces

If a list of complex subspaces can supply the columns
of an invertible matrix and each is spanned by algebraic
vectors, the columns can all be chosen algebraic.
-/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix OrbitDescent
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}

theorem AlgebraicSpace.exists_basis {W : I → Submodule ℂ (I → ℂ)}
    (h : ∀ i, AlgebraicSpace (W i)) (hd : A.det ≠ 0) (ha : ∀ i, A.col i ∈ W i) :
    ∃ B : Matrix I I ℂ, B.det ≠ 0 ∧ (∀ i, B.col i ∈ W i) ∧ ∀ i j, IsAlgebraic ℚ (B i j) := by
  have hg (S : Finset I) : ∃ B : Matrix I I ℂ, B.det ≠ 0 ∧ (∀ i, B.col i ∈ W i) ∧
      ∀ j ∈ S, ∀ i, IsAlgebraic ℚ (B i j) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨A,hd,ha,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨B,hB,hW,hs⟩ := ih
      have hv : ∃ v ∈ W j, (∀ i, IsAlgebraic ℚ (v i)) ∧ (B.updateCol j v).det ≠ 0 := by
        by_contra! hf
        let F := (LinearMap.proj j).comp B.cramer
        have ht : W j ≤ F.ker := by
          rw [← h j]
          exact Submodule.span_le.mpr fun v hv => hf v hv.1 hv.2
        have hu : (B.updateCol j (fun i => B i j)).det = 0 := ht (hW j)
        exact hB (by rwa [updateCol_eq_self] at hu)
      obtain ⟨v,hv,he,hn⟩ := hv
      refine ⟨_,hn,fun k => ?_,fun k hk i => ?_⟩
      · by_cases hl : k = j
        · subst k
          rwa [show (B.updateCol j v).col j = v from funext fun _ => updateCol_self]
        rw [show (B.updateCol j v).col k = B.col k from funext fun _ => updateCol_ne hl]
        exact hW k
      by_cases hl : k = j
      · rw [hl,updateCol_self]
        exact he i
      rw [updateCol_ne hl]
      exact hs k ((Finset.mem_insert.mp hk).resolve_left hl) i
  obtain ⟨B,hB,hW,hs⟩ := hg Finset.univ
  exact ⟨B,hB,hW,fun i j => hs j (Finset.mem_univ _) i⟩

variable {J : Type} {μ : J → Type} [∀ j, Fintype (μ j)] (W : ∀ j, Submodule ℂ (μ j × I → ℂ))

theorem ratios_iff_algebraicSpace : PluckerRatios W ↔ ∃ A : Matrix I I ℂ, A.det ≠ 0 ∧
    ∀ j, AlgebraicSpace ((W j).map (copyAction (μ j) A)) := by
  rw [pluckerRatios_iff_algebraic]
  constructor
  · rintro ⟨A,hA,ha⟩
    refine ⟨A,hA,fun j => ?_⟩
    obtain ⟨B,_,hb,he⟩ := ha j
    rw [← he,range_mulVecLin]
    apply le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1)
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Submodule.subset_span ⟨i,rfl⟩,fun k => hb k i⟩
  rintro ⟨A,hA,ha⟩
  refine ⟨A,hA,fun j => ?_⟩
  let V := (W j).map (copyAction (μ j) A)
  let S := {v | v ∈ V ∧ ∀ i, IsAlgebraic ℚ (v i)}
  have he : Submodule.span ℂ S = V := ha j
  have hd : Module.finrank ℂ V = Module.finrank ℂ (W j) :=
    (Submodule.equivMapOfInjective _ (copyAction_injective hA) (W j)).finrank_eq.symm
  have ht := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  rw [he,hd] at ht
  obtain ⟨b,hb,hV,hi⟩ := ht
  exact ⟨fun i k => b k i,hi,fun i k => (hb k).2 i,(range_mulVecLin _).trans hV⟩

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets

/-!
## Copy actions and algebraic changes of frame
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

/-! ## A common space for the filtered fibers -/

namespace ZilberPink.Fuchsian.FilteredLine.SectionJets

open Matrix Coordinates OrbitDescent
noncomputable section

variable {μ J : Type} [Fintype J] [DecidableEq J] {r : ℕ} {a : Fin r → ℤ} {B : J → Mat r}

def excluded (a : Fin r → ℤ) (i j : Fin r × J) := i.2 ≠ j.2 ∨ a j.1 < a i.1

theorem block_det (B : J → Mat r) : (blockDiagonal B).det ≠ 0 ↔ ∀ j, (B j).det ≠ 0 := by
  simp [det_blockDiagonal,Finset.prod_ne_zero_iff]

theorem block_inv (hb : ∀ j, (B j).det ≠ 0) :
    (blockDiagonal B)⁻¹ = blockDiagonal (fun j => (B j)⁻¹) := by
  apply inv_eq_right_inv
  rw [← blockDiagonal_mul,show (fun j => B j * (B j)⁻¹) = 1 from
    funext fun j => mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hb j)),blockDiagonal_one]

theorem block_copy (B : J → Mat r) (x : μ × (Fin r × J) → ℂ) (u : μ) (i : Fin r) (j : J) :
    copyAction μ (blockDiagonal B) x (u,i,j) = ∑ k, B j i k * x (u,k,j) := by
  change (∑ p : Fin r × J, (if j = p.2 then _ else 0) * _) = _
  rw [Fintype.sum_prod_type]
  simp

private theorem block_maps (hu : ∀ j, upper a (B j)) (i : Fin r × J) :
    (support (excluded a) i).map (copyAction μ (blockDiagonal B)) ≤ support (excluded a) i := by
  rintro _ ⟨x,hx,rfl⟩ u ⟨k,j⟩ h
  rw [block_copy]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : a k < a l
  · rw [hu j k l hl,zero_mul]
  rw [hx u (l,j) (h.imp_right fun hk => (le_of_not_gt hl).trans_lt hk),mul_zero]

variable [Fintype μ] (W : Submodule ℂ (μ × (Fin r × J) → ℂ))

theorem block_ratios_iff (a : Fin r → ℤ) (e : Fin r → μ) :
    PluckerRatios (diagram (excluded a) W) ↔
      ∃ B : J → Mat r, (∀ j, (B j).det ≠ 0 ∧ upper a (B j)) ∧
        AlgebraicSpace (W.map (copyAction μ (blockDiagonal B))) := by
  constructor
  · intro h
    obtain ⟨A,hd,hg,ha⟩ := exists_adapted_of_ratios (excluded a) (fun _ => by simp [excluded])
      (fun i => e i.1) h
    let B : J → Mat r := fun j k l => A (k,j) (l,j)
    have he : A = blockDiagonal B := by
      apply Matrix.ext
      rintro ⟨i,k⟩ ⟨j,l⟩
      by_cases hk : k = l
      · subst l
        exact (blockDiagonal_apply_eq B i j k).symm
      rw [blockDiagonal_apply_ne B i j hk,hg (j,l) (i,k) (.inl (Ne.symm hk))]
    have hb := (block_det B).mp (he ▸ hd)
    rw [he,block_inv hb] at ha
    refine ⟨_,fun j => ⟨((B j).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr (hb j))).ne_zero,?_⟩,ha⟩
    apply LineJet.upper_inverse (hb j)
    exact fun k l hkl => hg (l,j) (k,j) (.inr hkl)
  rintro ⟨B,hb,ha⟩
  have hd := (block_det B).mpr fun j => (hb j).1
  apply (ratios_iff_algebraicSpace _).mpr
  refine ⟨blockDiagonal B,hd,?_⟩
  rintro (_|i)
  · exact ha
  change AlgebraicSpace ((support (excluded a) i).map (copyAction μ (blockDiagonal B)))
  rw [Submodule.eq_of_le_of_finrank_le (block_maps (μ := μ) (fun j => (hb j).2) i)
    (Submodule.equivMapOfInjective _ (copyAction_injective hd) _).finrank_eq.le]
  exact support_algebraic _ _

end
end ZilberPink.Fuchsian.FilteredLine.SectionJets
