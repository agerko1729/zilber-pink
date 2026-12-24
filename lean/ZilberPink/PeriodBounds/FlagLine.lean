import ZilberPink.AREndHodge
import ZilberPink.PeriodBounds.Pfaffian
import ZilberPink.PluckerAction

/-!
# One Plücker line for a Hodge flag

Take the space of matrices carrying the standard flag into the given
flag. It is a left translate of the standard parabolic subspace, so
its ordered maximal minors transform by one polynomial representation.
-/

namespace ZilberPink.Coordinates.HorizontalDimension.FlagLine

open Set Matrix EndHodge
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ} (a : Fin r → ℤ)

private def standard := subspace (parabolicSpace a 1)
private def count := Module.finrank ℂ (standard a)
private abbrev Rows := Fin (count a) → Fin (r*r)

def size : ℕ := Fintype.card (Rows a)
private def rows : Fin (size a) ≃ Rows a := (Fintype.equivFin _).symm

private theorem exists_basis : ∃ C : Matrix (Fin (r*r)) (Fin (count a)) ℂ,
    C.mulVecLin.range = standard a ∧ LinearIndependent ℂ C.col := by
  have h := Submodule.exists_fun_fin_finrank_span_eq ℂ (standard a : Set (Vec (r*r)))
  rw [Submodule.span_eq] at h
  obtain ⟨b,_,hb,hi⟩ := h
  exact ⟨fun i j => b j i, (range_mulVecLin _).trans hb, hi⟩

private def columns (B : Mat r) := pair B 1 * (exists_basis a).choose

def generator (B : Mat r) : Vec (size a) := Plucker.minors (columns a B) ∘ rows a

def rep (A : Mat r) : Mat (size a) := (Plucker.power (count a) (pair A 1)).submatrix (rows a) (rows a)

@[simp] theorem rep_one : rep a 1 = 1 := by
  rw [rep,pair_one,Plucker.power_one,submatrix_one_equiv]

theorem rep_mul (A B : Mat r) : rep a (A * B) = rep a A * rep a B := by
  simp only [rep,submatrix_mul_equiv,← Plucker.power_mul,EndHodge.pair_mul,mul_one]

theorem det_ne {B : Mat r} (hB : B.det ≠ 0) : (rep a B).det ≠ 0 := by
  have h : rep a B * rep a B⁻¹ = 1 := by rw [← rep_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),rep_one]
  exact left_ne_zero_of_mul (show (rep a B).det * (rep a B⁻¹).det ≠ 0 by rw [← det_mul,h,det_one]; exact one_ne_zero)

private theorem columns_mul (A B : Mat r) : columns a (A * B) = pair A 1 * columns a B := by
  rw [columns,columns,← Matrix.mul_assoc,EndHodge.pair_mul,mul_one]

theorem generator_mul (A B : Mat r) : generator a (A * B) = (rep a A).mulVec (generator a B) := by
  rw [generator,columns_mul,Plucker.minors_mul_left,rep,submatrix_mulVec_equiv]
  have he : generator a B ∘ (rows a).symm = Plucker.minors (columns a B) := by
    ext i
    simp [generator]
  rw [he]

theorem rep_polynomial (i j : Fin (size a)) :
    ∃ p : MatrixWords.Pol r, ∀ A, rep a A i j = MatrixWords.eval A p := by
  have he (u v : Fin (r*r)) : ∃ q : MatrixWords.Pol r, ∀ A : Mat r, pair A 1 u v = MatrixWords.eval A q := by
    obtain ⟨k,l,rfl⟩ := exists_index u
    obtain ⟨s,t,rfl⟩ := exists_index v
    exact ⟨MvPolynomial.X (k,s) * MvPolynomial.C ((1 : Mat r) t l),by simp [MatrixWords.eval]⟩
  choose q hq using he
  refine ⟨∏ k, q (rows a i k) (rows a j k),fun A => ?_⟩
  simp only [rep,submatrix_apply,Plucker.power,map_prod,hq]

theorem regularHom (G : Set (Mat r)) : RegularHom G (rep a) where
  regular i j := by
    obtain ⟨p,hp⟩ := rep_polynomial a i j
    exact ⟨p,1,fun B _ => by simpa [MatrixWords.eval] using hp B⟩
  one := rep_one a
  mul A _ B _ := rep_mul a A B
  map σ A _ := by
    have h : (pair A 1).map σ = pair (A.map σ) 1 := by
      change (pair A 1).map σ.toRingHom = _
      rw [pair_map,Matrix.map_one _ (map_zero _) (map_one _)]
      rfl
    ext i j
    simp only [rep,submatrix_apply,Plucker.power,← h,Matrix.map_apply,map_prod]

theorem generator_polynomial (i : Fin (size a)) :
    ∃ p : MatrixWords.Pol r, ∀ A, generator a A i = MatrixWords.eval A p := by
  choose q hq using rep_polynomial a i
  refine ⟨∑ j, q j * MvPolynomial.C (generator a 1 j), fun A => ?_⟩
  have he := generator_mul a A 1
  rw [mul_one] at he
  simp only [he,mulVec,dotProduct,hq,map_sum,map_mul,MatrixWords.eval,MvPolynomial.eval_C]

theorem analyticAt (B : Mat r) : AnalyticAt ℂ (generator a) B := by
  have h : AnalyticAt ℂ (fun (A : Mat r) i j => A i j) B := analyticAt_id
  refine analyticAt_pi_iff.mpr fun i => ?_
  obtain ⟨p,hp⟩ := generator_polynomial a i
  simp_rw [hp]
  exact AnalyticAt.aeval_mvPolynomial (f := fun (A : Mat r) (ij : Fin r × Fin r) => A ij.1 ij.2)
    (fun ij => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp h ij.1) ij.2) p

variable {B C : Mat r}

private theorem independent (hB : B.det ≠ 0) : LinearIndependent ℂ (columns a B).col := by
  apply (exists_basis a).choose_spec.2.map' (pair B 1).mulVecLin
  refine LinearMap.ker_eq_bot.mpr (Function.LeftInverse.injective (g := (pair B⁻¹ 1).mulVec) ?_)
  intro u
  change (pair B⁻¹ 1).mulVec ((pair B 1).mulVec u) = u
  rw [mulVec_mulVec,EndHodge.pair_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),mul_one,pair_one,one_mulVec]

theorem ne_zero (hB : B.det ≠ 0) : generator a B ≠ 0 := by
  intro he
  apply Plucker.minors_ne_zero (independent a hB)
  ext s
  simpa [generator] using congrFun he ((rows a).symm s)

private theorem step_image (B : Mat r) (p : ℤ) : B.mulVec '' step a 1 p = step a B p := by
  rw [show B.mulVec '' step a 1 p = step a (B * 1) p from (columnSpace_mul ..).symm,mul_one]

private theorem mem_columns (hB : B.det ≠ 0) (v : Vec (r*r)) :
    v ∈ (columns a B).mulVecLin.range ↔ ∀ p, MapsTo (unpack v).mulVec (step a 1 p) (step a B p) := by
  rw [columns,mulVecLin_mul,LinearMap.range_comp,(exists_basis a).choose_spec.1]
  have hu := isUnit_iff_ne_zero.mpr hB
  constructor
  · rintro ⟨w,hw,rfl⟩ p z hz
    change (unpack ((pair B 1).mulVec w)).mulVec z ∈ _
    rw [unpack_mulVec,mul_one,← mulVec_mulVec,← step_image a B]
    exact mem_image_of_mem _ (hw p z hz)
  intro h
  refine ⟨(pair B⁻¹ 1).mulVec v,?_,?_⟩
  · intro p z hz
    obtain ⟨y,hy,he⟩ := (step_image a B p).ge (h p hz)
    change (unpack ((pair B⁻¹ 1).mulVec v)).mulVec z ∈ _
    rwa [unpack_mulVec,mul_one,← mulVec_mulVec,← he,mulVec_mulVec,nonsing_inv_mul B hu,one_mulVec]
  change (pair B 1).mulVec ((pair B⁻¹ 1).mulVec v) = v
  rw [mulVec_mulVec,EndHodge.pair_mul,mul_nonsing_inv B hu,mul_one,pair_one,one_mulVec]

theorem proportional (hB : B.det ≠ 0) (hC : C.det ≠ 0) (h : ∀ p, step a B p = step a C p) :
    ∃ c : ℂ, c ≠ 0 ∧ generator a C = c • generator a B := by
  have he : (columns a B).mulVecLin.range = (columns a C).mulVecLin.range := by
    ext v
    simp only [mem_columns a hB,mem_columns a hC,h]
  rw [range_mulVecLin,range_mulVecLin] at he
  obtain ⟨c,hc,h'⟩ := (Plucker.span_eq_iff (independent a hB) (independent a hC)).mp he
  exact ⟨c,hc,funext fun i => congrFun h' (rows a i)⟩

end
end ZilberPink.Coordinates.HorizontalDimension.FlagLine

/-! ## Infinitesimal stabilizer of the flag line -/

namespace ZilberPink.Coordinates.HorizontalDimension.FlagLine

open Matrix EndHodge Filter
open scoped Matrix.Norms.Elementwise Topology

noncomputable section

/-- When the Plücker velocity is proportional to the initial vector,
the normalized columns have zero derivative. -/
private theorem tangent {n k : ℕ} (T : ℂ → Matrix (Fin n) (Fin k) ℂ) (S : Matrix (Fin n) (Fin k) ℂ)
    (hT : ∀ i j, HasDerivAt (fun t => T t i j) (S i j) 0)
    (hi : LinearIndependent ℂ (T 0).col) (c : ℂ)
    (h : ∀ s, HasDerivAt (fun t => Plucker.minors (T t) s) (c * Plucker.minors (T 0) s) 0) :
    S.mulVecLin.range ≤ (T 0).mulVecLin.range := by
  obtain ⟨s,hs⟩ : ∃ s, Plucker.minors (T 0) s ≠ 0 := by
    by_contra! he
    exact Plucker.minors_ne_zero hi (funext he)
  let U t := (T t).submatrix s id
  let F t := T t * (U t)⁻¹
  have hf (i j) : HasDerivAt (fun t => F t i j) 0 0 := by
    simp_rw [F,U,Plucker.normalized_entry]
    convert (h (Function.update s j i)).fun_div (h s) hs using 1
    ring
  have he : ∀ᶠ t in 𝓝 0, F t * U t = T t := by
    filter_upwards [(h s).continuousAt.eventually_ne hs] with t ht
    dsimp only [F]
    rw [Matrix.mul_assoc,nonsing_inv_mul (U t) (isUnit_iff_ne_zero.mpr ht),Matrix.mul_one]
  have hS : S = F 0 * S.submatrix s id := by
    ext i j
    have hd : HasDerivAt (fun t => (F t * U t) i j) ((F 0 * S.submatrix s id) i j) 0 := by
      simp only [Matrix.mul_apply]
      refine HasDerivAt.fun_sum fun l _ => ?_
      simpa only [U,submatrix_apply,id_eq,zero_mul,zero_add] using (hf i l).fun_mul (hT (s l) j)
    exact (hT i j).unique (hd.congr_of_eventuallyEq (he.mono fun _ ht => congrArg (fun M => M i j) ht.symm))
  rw [hS]
  dsimp only [F]
  rw [Matrix.mul_assoc,mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

variable {r : ℕ} (a : Fin r → ℤ) {B : Mat r}

private theorem derivative (B X : Mat r) :
    HasDerivAt (fun t : ℂ => generator a ((1 + t • X) * B))
      ((fderiv ℂ (rep a) 1 X).mulVec (generator a B)) 0 := by
  have ht : HasDerivAt (fun t : ℂ => 1 + t • X) X 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0:ℂ)).smul_const X).const_add (1 : Mat r)
  have hr := ((regularHom a Set.univ).analyticAt (A:=1) (by simp)).differentiableAt.hasFDerivAt
  have hd := hr.comp_hasDerivAt_of_eq 0 ht (by simp)
  simp_rw [generator_mul]
  refine hasDerivAt_pi.mpr fun i => ?_
  simp only [mulVec,dotProduct]
  exact HasDerivAt.fun_sum fun j _ =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).mul_const _

private theorem columns_add (X B : Mat r) (t : ℂ) :
    columns a ((1 + t • X) * B) = columns a B + t • (pair X 1 * columns a B) := by
  have he : pair (1 + t • X) 1 = pair (1 : Mat r) 1 + t • pair X 1 := by
    ext i j
    obtain ⟨u,v,rfl⟩ := exists_index i
    obtain ⟨w,z,rfl⟩ := exists_index j
    simp only [pair_index,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,add_mul,mul_assoc]
  rw [columns_mul,he,pair_one,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul]

private theorem preserves_iff (hB : B.det ≠ 0) (X : Mat r) :
    (pair X 1 * columns a B).mulVecLin.range ≤ (columns a B).mulVecLin.range ↔
      X ∈ parabolicSpace a B := by
  rw [mulVecLin_mul,LinearMap.range_comp,Submodule.map_le_iff_le_comap]
  constructor
  · intro h p v hv
    have hb : pack B ∈ (columns a B).mulVecLin.range := by
      rw [mem_columns a hB,unpack_pack]
      exact fun j _ hu => (step_image a B j).le (Set.mem_image_of_mem _ hu)
    have hx := (mem_columns a hB ((pair X 1).mulVec (pack B))).mp (h hb)
    rw [unpack_mulVec,unpack_pack,mul_one] at hx
    obtain ⟨w,hw,rfl⟩ := (step_image a B p).ge hv
    rw [mulVec_mulVec]
    exact hx p hw
  intro h v hv
  have hk := (mem_columns a hB v).mp hv
  apply (mem_columns a hB ((pair X 1).mulVec v)).mpr
  rw [unpack_mulVec,mul_one]
  intro p w hw
  rw [← mulVec_mulVec]
  exact h p _ (hk p hw)

open private Plucker.span_le_iff from ZilberPink.Plucker

/-- The infinitesimal stabilizer of the Plücker line is exactly the flag
parabolic, including for a flag with repeated indices. -/
theorem stabilizer (hB : B.det ≠ 0) (X : Mat r) :
    (∃ c : ℂ, (fderiv ℂ (rep a) 1 X).mulVec (generator a B) = c • generator a B) ↔
      X ∈ parabolicSpace a B := by
  let T := fun t : ℂ => columns a ((1 + t • X) * B)
  let S := pair X 1 * columns a B
  have h₀ : T 0 = columns a B := by simp [T]
  have hd := derivative a B X
  rw [← preserves_iff a hB]
  constructor
  · rintro ⟨c,hc⟩
    rw [hc] at hd
    change S.mulVecLin.range ≤ _
    rw [← h₀]
    apply tangent T S _ (h₀.symm ▸ independent a hB) c
    · intro s
      have hs := hasDerivAt_pi.mp hd ((rows a).symm s)
      simpa only [T,h₀,generator,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Equiv.apply_symm_apply,
        zero_smul,add_zero,one_mul] using hs
    intro i j
    simp only [T,columns_add,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    simpa only [one_mul,id_eq] using ((hasDerivAt_id (0:ℂ)).mul_const (S i j)).const_add (columns a B i j)
  intro h
  rw [range_mulVecLin,range_mulVecLin] at h
  obtain ⟨D,hD⟩ := Plucker.span_le_iff.mp h
  let L := Submodule.span ℂ {generator a B}
  have hm (t : ℂ) : generator a ((1 + t • X) * B) ∈ L := by
    have he : T t = columns a B * (1 + t • D) := by
      dsimp only [T]
      rw [columns_add,hD,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
    change (Plucker.minors (T t) ∘ rows a) ∈ L
    rw [he,Plucker.minors_mul_right]
    exact L.smul_mem _ (Submodule.mem_span_singleton_self _)
  have hk : (fderiv ℂ (rep a) 1 X).mulVec (generator a B) ∈ L := by
    apply L.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
    filter_upwards with t
    rw [slope_def_module]
    exact L.smul_mem _ (L.sub_mem (hm t) (hm 0))
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hk
  exact ⟨c,hc.symm⟩

end
end ZilberPink.Coordinates.HorizontalDimension.FlagLine

/-! ## Closed incidence with a regular flag generator -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter Matrix
open scoped Topology
noncomputable section

variable {B C : ModelObj} {s m r : ℕ}

def ScalarVec (B : ModelObj) (s : B.X → Vec m) : Prop := ∀ i, Scalar B (fun y => s y i)

theorem FlagLine.regular (a : Fin r → ℤ) {S : B.X → Mat r} (hS : RegularMatrix B S) :
    ScalarVec B (FlagLine.generator a ∘ S) := by
  have h (p : MatrixWords.Pol r) : Scalar B (fun y => MatrixWords.eval (S y) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa [MatrixWords.eval] using Scalar.const B c
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hp => simpa [MatrixWords.eval] using hp.mul (hS i.1 i.2)
  intro i
  obtain ⟨p, hp⟩ := generator_polynomial a i
  simpa only [Function.comp_apply, hp] using h p

namespace ScalarVec
variable {v w : B.X → Vec m}

theorem comp (hv : ScalarVec B v) {f : C.X → B.X} (hf : C.M.RegularInCharts B.M f) :
    ScalarVec C (v ∘ f) := fun i => (hv i).comp hf

theorem map (hv : ScalarVec B v) (A : Vec m →ₗ[ℂ] Vec s) : ScalarVec B (A ∘ v) := by
  intro i
  simp only [Function.comp_apply, ← LinearMap.toMatrix'_mulVec A, mulVec, dotProduct]
  exact Scalar.sum _ fun j _ => (Scalar.const B _).mul (hv j)

theorem action (hv : ScalarVec B v) {M : B.X → Mat m} (hM : RegularMatrix B M) :
    ScalarVec B (fun y => (M y).mulVec (v y)) := fun i =>
  Scalar.sum Finset.univ (fun j _ => (hM i j).mul (hv j))

open private closed_eval from ZilberPink.PeriodBounds.Forms in
theorem closed_eq (hv : ScalarVec B v) (hw : ScalarVec B w) : IsClosed {y | v y = w y} := by
  have hz (i : Fin m) : IsClosed {y | v y i - w y i = 0} := by
    have h := closed_eval (fun y j => v y j + -(w y j)) (fun j => (hv j).add (hw j).neg)
      (MvPolynomial.X i)
    simpa only [MvPolynomial.eval_X, sub_eq_add_neg] using h
  have he : {y | v y = w y} = ⋂ i : Fin m, {y | v y i - w y i = 0} := by
    ext; simp [funext_iff, sub_eq_zero]
  rw [he]
  exact isClosed_iInter hz

theorem closed_column (hv : ScalarVec B v) (j : Fin m) :
    IsClosed {y | ∃ a : ℂ, v y = a • (Pi.single j 1 : Vec m)} := by
  let e : Vec m := Pi.single j 1
  have he : {y | ∃ a : ℂ, v y = a • e} = {y | v y = v y j • e} := by
    ext y
    simp only [mem_setOf_eq]
    exact ⟨fun ⟨a, ha⟩ => by rw [ha]; simp [e], fun h => ⟨_, h⟩⟩
  rw [he]
  exact hv.closed_eq (fun i => (hv j).mul (Scalar.const B _))
end ScalarVec

end
end ZilberPink.Coordinates.HorizontalDimension
