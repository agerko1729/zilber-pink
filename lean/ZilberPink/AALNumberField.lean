import ZilberPink.AALMonic
import ZilberPink.AALPuncturedCurve
import ZilberPink.NumberFieldPolynomial

/-!
# One number field for the pointed curve and its maps

Relative equations are taken in the given ambient models.
The curve has affine equations in one chart and its graph
in the base has homogeneous Segre equations.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve

open Set PrimeChart

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {M : ProjectiveModel X n}
  (A : M.SurjectiveCurve)

structure FieldData where
  K : IntermediateField ℚ ℂ
  finite : FiniteDimensional ℚ K
  imag : Complex.I ∈ K
  punctures : ∀ z ∈ A.P, z ∈ K
  param : ∀ e, A.proj.param.coeff e ∈ K
  point : ∀ i, A.C.M.chart A.proj.j (A.C.M.value A.w) i ∈ K
  linePoint : AffineLine.coord (A.proj.f (A.C.M.value A.w)) ∈ K
  baseChart : Fin n
  coord_ne : M.rep (A.f (A.C.M.value A.w)) baseChart ≠ 0
  basePoint : ∀ i, M.chart baseChart (A.f (A.C.M.value A.w)) i ∈ K
  curve : Finset (Pol A.C.n)
  curve_coeff : ∀ p ∈ curve, ∀ e, p.coeff e ∈ K
  curve_eq : ∀ v, v ∈ range (A.C.M.chart A.proj.j) ↔
    (∀ p ∈ curve, MvPolynomial.eval v p = 0) ∧ MvPolynomial.eval v A.proj.param ∉ A.P
  monic : ∀ i, ∃ q : Polynomial (Polynomial ℂ), q.Monic ∧ (∀ j k, (q.coeff j).coeff k ∈ K) ∧
    ∀ x, q.eval₂ (Polynomial.evalRingHom (AffineLine.coord (A.proj.f x))) (A.C.M.chart A.proj.j x i) = 0
  graph : Finset (Pol (A.C.n * n))
  graph_coeff : ∀ p ∈ graph, (∃ d, p.IsHomogeneous d) ∧ ∀ e, p.coeff e ∈ K
  graph_eq : ∀ u : A.C.M.Product M, A.f u.fst = u.snd ↔
    ∀ p ∈ graph, MvPolynomial.eval ((A.C.M.segre M).rep u) p = 0

private theorem coeffs (F : Finset (Pol m)) (hF : ∀ p ∈ F, ∀ e, IsAlgebraic ℚ (p.coeff e)) :
    ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ (∀ p ∈ F, ∀ e, p.coeff e ∈ S) := by
  classical
  let S := insert 0 (F.biUnion fun p => p.support.image p.coeff)
  refine ⟨S,?_,fun p hp e => ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact isAlgebraic_zero
    obtain ⟨p,hp,he⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp he
    exact hF p hp e
  by_cases he : e ∈ p.support
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image_of_mem _ he⟩)
  rw [MvPolynomial.notMem_support_iff.mp he]
  exact Finset.mem_insert_self _ _

private theorem bicoeffs (p : Fin m → Polynomial (Polynomial ℂ))
    (ha : ∀ i j k, IsAlgebraic ℚ (((p i).coeff j).coeff k)) :
    ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ ∀ i j k, ((p i).coeff j).coeff k ∈ S := by
  classical
  let T := fun i j => ((p i).coeff j).support.image ((p i).coeff j).coeff
  let S := insert 0 (Finset.univ.biUnion fun i => (p i).support.biUnion (T i))
  refine ⟨S,?_,fun i j k => ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact isAlgebraic_zero
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
    exact ha i j k
  by_cases he : ((p i).coeff j).coeff k = 0
  · rw [he]
    exact Finset.mem_insert_self _ _
  have hj : j ∈ (p i).support := Polynomial.mem_support_iff.mpr (fun h => he (by simp [h]))
  have hk : k ∈ ((p i).coeff j).support := Polynomial.mem_support_iff.mpr he
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image_of_mem _ hk⟩⟩)

theorem Arithmetic.exists_fieldData {A : M.SurjectiveCurve} {hM : M.StableOverAlgebraics}
    (h : A.Arithmetic hM) : Nonempty A.FieldData := by
  classical
  obtain ⟨F,hF,hFe⟩ := h.proj.equations
  obtain ⟨G,hG,hGe⟩ := h.graph
  obtain ⟨V,hV,hVc⟩ := coeffs (insert A.proj.param F) (by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h.proj.parameter
    exact hF p hp)
  obtain ⟨W,hW,hWc⟩ := coeffs G (fun p hp => (hG p hp).2)
  choose q hq hqc hqe using h.proj.monic
  obtain ⟨U,hU,hUc⟩ := bicoeffs q hqc
  let x := A.C.M.value A.w
  let z := AffineLine.coord (A.proj.f x)
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (M.nonzero (A.f x))
  let a := A.C.M.chart A.proj.j x
  let b := M.chart j (A.f x)
  let S := insert Complex.I (insert z (A.P ∪ (V ∪ U) ∪ W ∪ Finset.univ.image a ∪ Finset.univ.image b))
  have hS : ∀ w ∈ S, IsAlgebraic ℚ w := by
    intro w hw
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at hw
    rcases hw with rfl | rfl | ((((hw | hw) | hw) | ⟨i,_,rfl⟩) | ⟨i,_,rfl⟩)
    · apply IsAlgebraic.of_pow (n := 2) (by decide)
      rw [Complex.I_sq]
      exact isAlgebraic_one.neg
    · exact (h.proj.algebraicPoint_iff x).mp h.marked
    · exact h.proj.punctures _ hw
    · exact hw.elim (hV _) (hU _)
    · exact hW _ hw
    · exact h.proj.stable.chart_algebraic h.marked (A.proj.coord_ne x) i
    · exact hM.chart_algebraic (h.algebraic_image h.marked) hj i
  let K := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hk : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (fun w hw => (hS w hw).isIntegral)
  have hm {w : ℂ} (hw : w ∈ S) : w ∈ K := IntermediateField.subset_adjoin ℚ _ hw
  have hv {w : ℂ} (hw : w ∈ V) : w ∈ K := hm (by simp [S,hw])
  have hw {w : ℂ} (hw : w ∈ W) : w ∈ K := hm (by simp [S,hw])
  refine ⟨{
    K := K
    finite := hk
    imag := hm (by simp [S])
    punctures := fun u hu => hm (by simp [S,hu])
    param := fun e => hv (hVc _ (Finset.mem_insert_self _ _) e)
    point := fun i => hm (show a i ∈ S by simp [S])
    linePoint := hm (show z ∈ S by simp [S])
    baseChart := j
    coord_ne := hj
    basePoint := fun i => hm (show b i ∈ S by simp [S])
    curve := F
    curve_coeff := fun p hp e => hv (hVc p (Finset.mem_insert_of_mem hp) e)
    curve_eq := hFe
    monic := fun i => ⟨q i,hq i,fun j k => hm (by simp [S,hUc i j k]),hqe i⟩
    graph := G
    graph_coeff := fun p hp => ⟨(hG p hp).1,fun e => hw (hWc p hp e)⟩
    graph_eq := fun u => ?_ }⟩
  exact (Set.ext_iff.mp hGe u).trans (and_iff_right (mem_univ u))

end ZilberPink.Coordinates.ProjectiveModel.SurjectiveCurve

namespace ZilberPink.Coordinates.ProjectiveModel

theorem StableOverAlgebraics.exists_pointed_curve {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n : ℕ} {M : ProjectiveModel X n} (hM : M.StableOverAlgebraics) (hs : M.Smooth) :
    ∃ A : M.SurjectiveCurve, A.Arithmetic hM ∧ 0 ∈ A.P ∧ 1 ∈ A.P ∧ Nonempty A.FieldData := by
  obtain ⟨A,h,h₀,h₁⟩ := hM.exists_surjective_curve_two_punctures hs
  exact ⟨A,h,h₀,h₁,h.exists_fieldData⟩

end ZilberPink.Coordinates.ProjectiveModel
