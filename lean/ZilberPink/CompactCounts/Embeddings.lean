import ZilberPink.HeightEmbedding
import ZilberPink.PointBounds.Projective

/-!
# Degrees and coordinate heights of conjugate points
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates
noncomputable section
variable {n : ℕ} {v : Vec n} {H : ℝ}

theorem coordinateHeights.conjugate (h : coordinateHeights v H) (σ : ℂ ≃+* ℂ) :
    coordinateHeights (σ ∘ v) H := by
  intro i
  refine ⟨IsAlgebraic.algHom σ.toRingHom.toRatAlgHom (h i).1, ?_⟩
  have he : minpoly ℚ ((σ ∘ v) i) = minpoly ℚ (v i) :=
    minpoly.algHom_eq σ.toRingHom.toRatAlgHom σ.injective (v i)
  rw [he]
  exact (h i).2

theorem coordinateDegree_conjugate (v : Vec n) (σ : ℂ ≃+* ℂ) :
    coordinateDegree (σ ∘ v) = coordinateDegree v := by
  let K := IntermediateField.adjoin ℚ (range v)
  let f := σ.toRingHom.toRatAlgHom
  have he : K.map f = IntermediateField.adjoin ℚ (range (σ ∘ v)) := by
    rw [IntermediateField.adjoin_map, range_comp]
    rfl
  unfold coordinateDegree
  rw [← he]
  exact (K.equivMap f).toLinearEquiv.finrank_eq.symm

variable {B : ModelObj} {x y : B.X} {j : Fin B.n} {σ : ℂ ≃+* ℂ}

theorem projectiveDegree_of_conjugate_chart (hx : B.M.rep x j ≠ 0) (hy : B.M.rep y j ≠ 0)
    (he : B.M.chart j y = σ ∘ B.M.chart j x) : projectiveDegree B y = projectiveDegree B x := by
  rw [projectiveDegree_eq_chart y hy,projectiveDegree_eq_chart x hx,he,coordinateDegree_conjugate]

/-- Conjugating the chosen embedding leaves the representing
number field and its projective height unchanged. -/
theorem ProjectiveHeightAtMost.conjugate_chart (h : ProjectiveHeightAtMost B x H)
    (hx : B.M.rep x j ≠ 0) (hy : B.M.rep y j ≠ 0)
    (he : B.M.chart j y = σ ∘ B.M.chart j x) : ProjectiveHeightAtMost B y H := by
  obtain ⟨K,hK,hN,τ,u,a,ha,hu,hH⟩ := h
  letI := hK
  letI := hN
  have hj : σ (τ (u j)) ≠ 0 := by
    rw [hu j] at hx
    exact (map_ne_zero σ).mpr (right_ne_zero_of_mul hx)
  refine ⟨K,hK,hN,σ.toRingHom.comp τ,u,B.M.rep y j / σ (τ (u j)),div_ne_zero hy hj,?_,hH⟩
  intro i
  have hi := congrFun he i
  change B.M.rep y i / B.M.rep y j = σ (B.M.rep x i / B.M.rep x j) at hi
  rw [hu i,hu j,mul_div_mul_left _ _ ha,map_div₀] at hi
  change B.M.rep y i = B.M.rep y j / σ (τ (u j)) * σ (τ (u i))
  rw [(div_eq_iff hy).mp hi]
  ring

end
end ZilberPink.ConjugateCount

/-!
## The archimedean part of logarithmic height

Each real place occurs once among the complex embeddings. Each
complex place occurs twice. The finite places contribute nonnegative
terms to the logarithmic height of a scalar.
-/

namespace ZilberPink.HeightBox

open NumberField
variable {K : Type*} [Field K] [NumberField K]

theorem sum_posLog_embedding_le_logHeight₁ (x : K) :
    (∑ σ : K →+* ℂ, Real.posLog ‖σ x‖) ≤ Height.logHeight₁ x := by
  classical
  rw [NumberField.logHeight₁_eq]
  apply le_trans _ (le_add_of_nonneg_right (finsum_nonneg fun _ => Real.posLog_nonneg))
  rw [← Finset.univ.sum_fiberwise (fun σ => InfinitePlace.mk σ)]
  apply Finset.sum_le_sum
  intro w _
  have he (σ : K →+* ℂ) (hσ : σ ∈ Finset.univ.filter (fun τ => InfinitePlace.mk τ = w)) :
      Real.posLog ‖σ x‖ = Real.posLog (w x) := by
    rw [← (Finset.mem_filter.mp hσ).2]
    rfl
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

end ZilberPink.HeightBox

/-!
## Heights on principal open sets

Adjoining the inverse of a nonvanishing polynomial with algebraic
coefficients increases the coordinate height bound at most linearly.
No restriction on the joint degree is needed.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates Precision MvPolynomial
open scoped NumberField
noncomputable section
variable {n : ℕ} {v : Vec n}

theorem coordinateHeights.arithmeticCost {h : ℕ}
    (hv : coordinateHeights v ((h:ℝ)*Real.log 2)) :
    Locus.ArithmeticCost v (Module.finrank ℚ Gaussian.field * coordinateDegree v) h := by
  let K := IntermediateField.adjoin ℚ (range v)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (hv i).1.isIntegral)
  let J := Gaussian.field ⊔ K
  have : NumberField J := NumberField.of_module_finite ℚ J
  refine ⟨J,inferInstance,le_sup_left,fun i => (show K ≤ J from le_sup_right)
    (IntermediateField.subset_adjoin ℚ _ (mem_range_self i)),
    IntermediateField.finrank_sup_le _ _,?_⟩
  intro E hE _ u hu i
  letI := hE
  have hh := (hv i).2.root (minpoly.irreducible (hv i).1.isIntegral)
    (isRoot_of_eval (u i) (by rw [show (u i : ℂ) = v i from congrFun hu i];exact minpoly.aeval ℚ _))
  rw [LineApprox.absoluteHeight,div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)] at hh
  rw [HeightLE,mul_right_comm]
  exact hh

theorem algebraic_eval (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ e, IsAlgebraic ℚ (p.coeff e)) (hv : ∀ i, IsAlgebraic ℚ (v i)) :
    IsAlgebraic ℚ (eval v p) := by
  let L := algebraicClosure ℚ ℂ
  rw [← mem_algebraicClosure_iff,eval_eq']
  exact L.sum_mem fun m _ => L.mul_mem (mem_algebraicClosure_iff.mpr (hp m))
    (L.prod_mem fun i _ => mem_algebraicClosure_iff.mpr ((hv i).isIntegral.pow _).isAlgebraic)

/-- Heights in units of log 2 on the affine realization of a
principal open set. -/
theorem inverse_chart_heights (p : MvPolynomial (Fin n) ℂ)
    (hp : ∀ e, IsAlgebraic ℚ (p.coeff e)) :
    ∃ C : ℕ, ∀ (v : Vec n) (h : ℕ), coordinateHeights v ((h:ℝ)*Real.log 2) →
      eval v p ≠ 0 → coordinateHeights (Fin.cons (eval v p)⁻¹ v) ((C*(1+h):ℕ)*Real.log 2) := by
  obtain ⟨C,hC⟩ := arithmetic_ratio_cost 1 p
  refine ⟨C+1,fun v h hv hn => ?_⟩
  let z := (eval v p)⁻¹
  have ha : IsAlgebraic ℚ z := (algebraic_eval p hp (fun i => (hv i).1)).inv
  obtain ⟨J,hJ,_,hj,_,hh⟩ := hC hv.arithmeticCost hn ha (by simp [z])
  letI := hJ
  let w : J := ⟨z,hj 0⟩
  have hu := hh J le_rfl (fun _ => w) rfl 0
  have h₀ : HeightAtMost (minpoly ℚ z) ((C*(1+h):ℕ)*Real.log 2) := by
    refine ⟨J,inferInstance,hJ,w,isRoot_of_eval w (minpoly.aeval ℚ z),?_⟩
    rw [LineApprox.absoluteHeight,div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos),mul_right_comm]
    exact hu
  have ht (d : ℕ) (hd : d ≤ (C+1)*(1+h)) : (d:ℝ)*Real.log 2 ≤ ((C+1)*(1+h):ℕ)*Real.log 2 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (by positivity)
  intro i
  induction i using Fin.cases with
  | zero => exact ⟨ha,h₀.mono (ht _ (by rw [Nat.add_mul];omega))⟩
  | succ i => exact ⟨(hv i).1,(hv i).2.mono (ht _ (by rw [Nat.add_mul];omega))⟩

theorem coordinateDegree_le_cons {z : ℂ} {H : ℝ}
    (h : coordinateHeights (Fin.cons z v) H) :
    coordinateDegree v ≤ coordinateDegree (Fin.cons z v) := by
  let K := IntermediateField.adjoin ℚ (range (Fin.cons z v : Vec (n+1)))
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (h i).1.isIntegral)
  have he : IntermediateField.adjoin ℚ (range v) ≤ K := by
    apply IntermediateField.adjoin.mono ℚ
    rintro _ ⟨i,rfl⟩
    exact ⟨i.succ,rfl⟩
  exact IntermediateField.finrank_le_of_le_right he

end
end ZilberPink.ConjugateCount

/-!
## Distinct embeddings of a tuple with prescribed fixed constants

The orbit of an algebraic tuple has size its joint field degree.
The stabilizer of finitely many complex constants still accounts
for a uniform positive fraction. The archimedean height estimate
then puts a positive fraction in a bounded box.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates Precision.LineApprox
open scoped NumberField
noncomputable section
variable {n : ℕ} {v : Vec n} {H : ℝ}

theorem tuple_embeddings (h : coordinateHeights v H) :
    ∃ F : Finset (Vec n), F.card = coordinateDegree v ∧
      (∀ u, u ∈ F ↔ ∃ σ : ℂ ≃+* ℂ, σ ∘ v = u) ∧
      (∑ u ∈ F, ∑ i, Real.posLog ‖u i‖) ≤ n * H * F.card := by
  classical
  let K := IntermediateField.adjoin ℚ (range v)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact (h i).1.isIntegral)
  have : NumberField K := NumberField.of_module_finite ℚ K
  let w (i) : K := ⟨v i,IntermediateField.subset_adjoin ℚ _ (mem_range_self i)⟩
  let f := fun (σ : K →+* ℂ) i => σ (w i)
  have hf : Function.Injective f := by
    intro σ τ he
    have hg : σ.toRatAlgHom = τ.toRatAlgHom := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      rintro _ ⟨i,rfl⟩
      exact congrFun he i
    exact congrArg AlgHom.toRingHom hg
  let F := Finset.univ.image f
  have hd : F.card = Module.finrank ℚ K := by
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,NumberField.Embeddings.card]
  refine ⟨F,hd,?_,?_⟩
  · intro u
    constructor
    · intro hu
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨τ,hτ⟩ := aut_embeddings (algebraMap K ℂ) σ
      exact ⟨τ,funext fun i => hτ (w i)⟩
    rintro ⟨τ,rfl⟩
    exact Finset.mem_image.mpr ⟨τ.toRingHom.comp (algebraMap K ℂ),Finset.mem_univ _,rfl⟩
  have hi (i) : Height.logHeight₁ (w i) ≤ H * F.card := by
    rw [hd,← div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)]
    exact (h i).2.root (minpoly.irreducible (h i).1.isIntegral)
      (isRoot_of_eval (w i) (minpoly.aeval ℚ (v i)))
  rw [Finset.sum_image hf.injOn, Finset.sum_comm]
  calc
    _ ≤ ∑ i : Fin n, H * F.card :=
      Finset.sum_le_sum fun i _ => (HeightBox.sum_posLog_embedding_le_logHeight₁ (w i)).trans (hi i)
    _ = _ := by simp [mul_assoc]

private theorem fixed_tuples (S : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {v : Vec n} {H : ℝ}, coordinateHeights v H →
      ∃ E : Finset (Vec n), δ * coordinateDegree v ≤ E.card ∧
        (∀ u ∈ E, ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) ∧ σ ∘ v = u) ∧
        (∑ u ∈ E, ∑ i, Real.posLog ‖u i‖) ≤ n * H * coordinateDegree v := by
  classical
  obtain ⟨T,hT⟩ := finite_representatives S
  have hp : 0 < (T.card : ℝ) + 1 := by positivity
  refine ⟨((T.card : ℝ) + 1)⁻¹, inv_pos.mpr hp, ?_⟩
  intro n v H hv
  obtain ⟨F,hd,hF,hb⟩ := tuple_embeddings hv
  let E := F.filter (fun u => ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) ∧ σ ∘ v = u)
  let A := fun ρ : ℂ ≃+* ℂ => E.image fun u => ρ ∘ u
  have hc : F ⊆ T.biUnion A := by
    intro u hu
    obtain ⟨σ,rfl⟩ := (hF _).mp hu
    obtain ⟨ρ,hρ,ν,hν,he⟩ := hT σ
    have hn : ν ∘ v ∈ E := Finset.mem_filter.mpr ⟨(hF _).mpr ⟨ν,rfl⟩,ν,hν,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨ρ,hρ,Finset.mem_image.mpr
      ⟨ν ∘ v,hn,funext fun i => (he _ (hv i).1).symm⟩⟩
  have hcard : F.card ≤ T.card * E.card := calc
    _ ≤ (T.biUnion A).card := Finset.card_le_card hc
    _ ≤ ∑ ρ ∈ T, (A ρ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ T, E.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = _ := by simp
  rw [← hd]
  refine ⟨E,?_,fun _ hu => (Finset.mem_filter.mp hu).2,?_⟩
  · rw [inv_mul_le_iff₀ hp]
    have h' : (F.card : ℝ) ≤ (T.card : ℝ) * E.card := by exact_mod_cast hcard
    linarith only [h',Nat.cast_nonneg (α:=ℝ) E.card]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)).trans hb

/-- The degree is unrestricted. The logarithmic radius grows at
most linearly with the coordinate heights. -/
theorem bounded_tuples (S : Finset ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {v : Vec n} {H : ℝ}, coordinateHeights v H →
      ∃ E : Finset (Vec n), δ * coordinateDegree v ≤ E.card ∧ ∀ u ∈ E,
        ‖u‖ ≤ Real.exp (((n:ℝ) * max H 0 + 1) / δ) ∧
          ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) ∧ σ ∘ v = u := by
  classical
  obtain ⟨c,hc,h⟩ := fixed_tuples S
  let δ := c / 2
  have hp : 0 < δ := half_pos hc
  refine ⟨δ,hp,?_⟩
  intro n v H hv
  obtain ⟨F,hF,ha,hb⟩ := h hv
  let L := ((n:ℝ) * max H 0 + 1) / δ
  have hl : 0 < L := by unfold L; positivity
  let f := fun u : Vec n => ∑ i, Real.posLog ‖u i‖
  let E := F.filter fun u => f u ≤ L
  have he : E ⊆ F := Finset.filter_subset _ _
  have hh : (↑(F \ E).card : ℝ) * L ≤ (δ * coordinateDegree v) * L := calc
    _ = ∑ _ ∈ F \ E, L := by simp
    _ ≤ ∑ u ∈ F \ E, f u := Finset.sum_le_sum fun u hu => by
      obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hu
      exact le_of_not_ge fun hh => hn (Finset.mem_filter.mpr ⟨hu,hh⟩)
    _ ≤ ∑ u ∈ F, f u := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)
    _ ≤ (n:ℝ) * H * coordinateDegree v := hb
    _ ≤ ((n:ℝ) * max H 0 + 1) * coordinateDegree v :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_max_left H 0)
        (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one)) (Nat.cast_nonneg _)
    _ = _ := by unfold L; field_simp
  have ht := le_of_mul_le_mul_right hh hl
  have hd : (↑(F \ E).card : ℝ) + E.card = F.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card he
  refine ⟨E,?_,fun u hu => ⟨?_,ha u (he hu)⟩⟩
  · unfold δ at ht ⊢
    linarith only [hF,ht,hd]
  apply (pi_norm_le_iff_of_nonneg (Real.exp_nonneg L)).mpr
  intro i
  have hi : Real.posLog ‖u i‖ ≤ L := (Finset.single_le_sum
    (fun k _ => Real.posLog_nonneg (x:=‖u k‖)) (Finset.mem_univ i)).trans (Finset.mem_filter.mp hu).2
  by_cases hn : u i = 0
  · rw [hn,norm_zero]
    exact Real.exp_nonneg _
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hn)).mp ((le_max_right _ _).trans hi)

end
end ZilberPink.ConjugateCount

/-!
## Positive proportions under equivariant projections

All fibers of an equivariant map of transitive finite orbits have
the same cardinality. A proportion of the joint degree therefore
gives the same proportion of the degree after projection.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates
noncomputable section
variable {m n : ℕ}

theorem degree_projection (f : Vec m → Vec n) (v : Vec m)
    (hf : ∀ (σ : ℂ ≃+* ℂ) u, f (σ ∘ u) = σ ∘ f u)
    {H K : ℝ} (hv : coordinateHeights v H) (hw : coordinateHeights (f v) K)
    (E : Finset (Vec m)) (he : ∀ u ∈ E, ∃ σ : ℂ ≃+* ℂ, σ ∘ v = u)
    {δ : ℝ} (hcard : δ * coordinateDegree v ≤ E.card) :
    δ * coordinateDegree (f v) ≤ (E.image f).card := by
  classical
  obtain ⟨A,ha,hA,_⟩ := tuple_embeddings hv
  obtain ⟨B,hb,hB,_⟩ := tuple_embeddings hw
  let F := fun z : Vec n => A.filter fun u => f u = z
  have he' : E ⊆ A := fun u hu => (hA _).mpr (he u hu)
  have hmap : MapsTo f (↑A) (↑B) := by
    intro u hu
    obtain ⟨σ,rfl⟩ := (hA _).mp hu
    exact (hB _).mpr ⟨σ,(hf σ v).symm⟩
  have hinj (σ : ℂ ≃+* ℂ) : Function.Injective (fun u : Vec m => σ ∘ u) :=
    fun _ _ h => funext fun i => σ.injective (congrFun h i)
  have hle (z : Vec n) (σ : ℂ ≃+* ℂ) : (F z).card ≤ (F (σ ∘ z)).card := by
    rw [← Finset.card_image_of_injective (F z) (hinj σ)]
    apply Finset.card_le_card
    intro u hu
    obtain ⟨w,hw',rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hw',heq⟩ := Finset.mem_filter.mp hw'
    obtain ⟨τ,rfl⟩ := (hA _).mp hw'
    exact Finset.mem_filter.mpr ⟨(hA _).mpr ⟨τ.trans σ,rfl⟩,by rw [hf,heq]⟩
  let d := (F (f v)).card
  have hd : 0 < d := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr
    ⟨(hA _).mpr ⟨RingEquiv.refl ℂ,rfl⟩,rfl⟩⟩
  have hh (z : Vec n) (hz : z ∈ B) : (F z).card = d := by
    obtain ⟨σ,rfl⟩ := (hB _).mp hz
    apply le_antisymm _ (hle (f v) σ)
    have ht := hle (σ ∘ f v) σ.symm
    rwa [show σ.symm ∘ σ ∘ f v = f v from funext fun i => σ.symm_apply_apply _] at ht
  have hAB : A.card = B.card * d := calc
    _ = ∑ z ∈ B, (F z).card := Finset.card_eq_sum_card_fiberwise hmap
    _ = _ := by rw [Finset.sum_congr rfl hh]; simp
  have hE : E.card ≤ (E.image f).card * d := calc
    _ = ∑ z ∈ E.image f, (E.filter fun u => f u = z).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ hu => Finset.mem_image_of_mem _ hu)
    _ ≤ ∑ z ∈ E.image f, d := Finset.sum_le_sum fun z hz => by
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
      rw [← hh _ (hmap (he' hu))]
      exact Finset.card_le_card (Finset.filter_subset_filter _ he')
    _ = _ := by simp
  rw [← ha,hAB,Nat.cast_mul,← mul_assoc,hb] at hcard
  apply le_of_mul_le_mul_right (hcard.trans ?_) (Nat.cast_pos.mpr hd)
  exact_mod_cast hE

end
end ZilberPink.ConjugateCount
