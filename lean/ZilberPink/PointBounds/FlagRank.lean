import ZilberPink.FlagSlice
import ZilberPink.GraphTangents
import ZilberPink.HiggsScalarMatrix
import ZilberPink.LowerGrade
import ZilberPink.PointBounds.FieldDirections
import ZilberPink.PointBounds.Flags
import ZilberPink.PointBounds.Incidence

/-!
# Field derivatives of a Hodge flag

If a splitting moves with a derivative of its grading in the
parabolic, its flag is stationary. In a lowering gauge stationarity
forces every entry of the gauge to have zero derivative.
-/

namespace ZilberPink.Coordinates.FlagGerm

open Set ArithmeticDerivation
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B H R S T : Mat r} (δ : ArithmeticDerivation)

private def Upper (a : Fin r → ℤ) (T : Mat r) := ∀ i j, a i < a j → T i j = 0

private theorem Upper.sub (hS : Upper a S) (hT : Upper a T) : Upper a (S - T) :=
  fun i j h => by rw [Matrix.sub_apply,hS _ _ h,hT _ _ h,sub_self]

private theorem Upper.mul (hS : Upper a S) (hT : Upper a T) : Upper a (S*T) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : a i < a k
  · rw [hS _ _ hk,zero_mul]
  rw [hT _ _ (by omega : a k < a j),mul_zero]

private theorem Upper.derivative (hT : Upper a T) : Upper a (δ.mat T) :=
  fun i j h => by rw [mat,hT _ _ h,map_zero]

private theorem upper_of_step {C D : Mat r} (hc : C.det ≠ 0)
    (he : ∀ k, step a D k = step a C k) : Upper a (C⁻¹*D) := by
  intro i j hij
  exact (mem_step_iff a C (isUnit_iff_ne_zero.mpr hc) _ _).mp
    ((he _).subset (column_mem_step a D j)) i hij.not_ge

private theorem diagonal_fixed (w : ℤ) (a : Fin r → ℤ) :
    δ.mat (Matrix.diagonal (fun i => ((2*a i - w : ℤ) : ℂ))) = 0 := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [mat,Matrix.diagonal_apply_eq,Matrix.zero_apply]
    generalize 2*a i-w = n
    simp
  simp [mat,h]

private theorem grade_velocity (hh : H.det ≠ 0)
    (hm : δ.mat (grade w a H) ∈ parabolicSpace a H) : Upper a (H⁻¹*δ.mat H) := by
  let d : Fin r → ℂ := fun i => ((2*a i - w : ℤ) : ℂ)
  let D := Matrix.diagonal d
  have hu := isUnit_iff_ne_zero.mpr hh
  have hD : δ.mat D = 0 := diagonal_fixed δ w a
  have he : H⁻¹ * δ.mat (grade w a H) * H = H⁻¹ * δ.mat H * D - D * (H⁻¹ * δ.mat H) := by
    change H⁻¹ * δ.mat (H * D * H⁻¹) * H = _
    rw [δ.mat_mul,δ.mat_mul,hD,δ.mat_inv hh]
    simp only [mul_zero,add_zero,mul_neg,←sub_eq_add_neg,mul_sub,sub_mul,mul_assoc,
      H.nonsing_inv_mul hu,mul_one,Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  have hv := (lowerCoordinates_eq_zero_iff a H _ hu).mpr hm
  intro i j hij
  have hm : (i,j) ∈ lowerEntries a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩
  have hz := congrFun hv ⟨(i,j),hm⟩
  change (H⁻¹ * δ.mat (grade w a H) * H) i j = 0 at hz
  rw [he,Matrix.sub_apply,show D = Matrix.diagonal d from rfl,Matrix.mul_diagonal,
    Matrix.diagonal_mul,mul_comm (d i),←mul_sub] at hz
  refine (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr ?_)
  unfold d
  exact_mod_cast (show 2*a j-w ≠ 2*a i-w by omega)

/-- The two matrix products used to test stationarity are block
triangular in opposite directions and one has zero diagonal blocks. -/
theorem stationary_gauge (hb : B.det ≠ 0) (hh : H.det ≠ 0) (hr : R.det ≠ 0)
    (hl : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (he : ∀ l, step a H l = step a (B * R⁻¹) l) (hB : δ.mat B = 0)
    (hm : δ.mat (grade w a H) ∈ parabolicSpace a H) : δ.mat R = 0 := by
  have ub := isUnit_iff_ne_zero.mpr hb
  have ur := isUnit_iff_ne_zero.mpr hr
  have uh := isUnit_iff_ne_zero.mpr hh
  let C := B * R⁻¹
  let T := R * B⁻¹ * H
  have hc : C.det ≠ 0 := by
    rw [show C = B*R⁻¹ from rfl,Matrix.det_mul]
    exact mul_ne_zero hb (R.isUnit_nonsing_inv_det ur).ne_zero
  have hT : Upper a T := by
    have h := upper_of_step hc he
    simpa only [C,Matrix.mul_inv_rev,R.nonsing_inv_nonsing_inv ur] using h
  have hU : Upper a (H⁻¹*C) := upper_of_step hh (fun l => (he l).symm)
  have hEq : (δ.mat T - T*(H⁻¹*δ.mat H))*(H⁻¹*C) = δ.mat R * R⁻¹ := by
    simp only [T,C,δ.mat_mul,δ.mat_inv hb,hB,mul_zero,zero_mul,neg_zero,zero_add,mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ uh,Matrix.nonsing_inv_mul_cancel_left _ _ ub,
      add_sub_cancel_right]
  have hupper : Upper a (δ.mat R * R⁻¹) := hEq ▸
    ((hT.derivative δ).sub (hT.mul (grade_velocity δ hh hm))).mul hU
  have hz : δ.mat R * R⁻¹ = 0 := by
    ext i j
    by_cases h : a i < a j
    · exact hupper i j h
    rw [Matrix.mul_apply,Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : a k ≤ a i
    · change δ (R i k) * _ = 0
      rw [hl _ _ hk,show δ ((1 : Mat r) i k) = 0 from congrFun (congrFun δ.mat_one i) k,zero_mul]
    have he : k ≠ j := fun h' => hk (h' ▸ le_of_not_gt h)
    rw [LowerGauge.inv_lower hr hl k j (by omega),Matrix.one_apply,if_neg he,mul_zero]
  have he := congrArg (fun X => X*R) hz
  simpa only [mul_assoc,R.nonsing_inv_mul ur,mul_one,zero_mul] using he

theorem fixed_grade (hh : H.det ≠ 0) (hH : δ.mat H = 0) : δ.mat (grade w a H) = 0 := by
  rw [grade,δ.mat_mul,δ.mat_mul,δ.mat_inv hh,diagonal_fixed,hH]
  simp

theorem derivative_mem_span {ι : Type} {Z : ι → Mat r} (hZ : ∀ i, δ.mat (Z i) = 0)
    (hS : S ∈ Submodule.span ℂ (range Z)) : δ.mat S ∈ Submodule.span ℂ (range Z) := by
  let K := Submodule.span ℂ (range Z)
  induction hS using Submodule.span_induction with
  | mem T h => obtain ⟨i,rfl⟩ := h; rw [hZ]; exact K.zero_mem
  | zero => rw [δ.mat_zero]; exact K.zero_mem
  | add U W _ _ hu hw => rw [δ.mat_add]; exact K.add_mem hu hw
  | smul c U hU hu =>
      have he : δ.mat (c • U) = c • δ.mat U + δ c • U := by
        ext i j
        simp only [mat,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,δ.leibniz]
        rw [mul_comm (δ c)]
      rw [he]
      exact K.add_mem (K.smul_mem c hu) (K.smul_mem _ hU)

end
end ZilberPink.Coordinates.FlagGerm

/-!
# A dimension bound for the coordinates of a flag

Fix the coefficients of the coordinate chart and generators of a
matrix space K. If the grading of a splitting belongs to K, all
remaining field derivatives of the chart coordinates factor
through the image of K modulo the flag parabolic. Neither reality
of the splitting nor closure of K under brackets is required.
-/

namespace ZilberPink.Coordinates.FlagGerm

open ArithmeticDerivation Set Module
noncomputable section

variable {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B H R : Mat r}
    {L : Mat r →ₗ[ℂ] Vec k} {A : Set ℂ}

private def toFrame : (Fin r × Fin r → ℂ) →ₗ[ℂ] Mat r where
  toFun v i j := v (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coeff (L : Mat r →ₗ[ℂ] Vec k) := LinearMap.toMatrix' (L.comp toFrame)

/-- Frame entries and coefficients of the fixed linear projection. -/
def constants (B : Mat r) (L : Mat r →ₗ[ℂ] Vec k) : Set ℂ :=
  range (fun ij : Fin r × Fin r => B ij.1 ij.2) ∪
    range (fun ij : Fin k × (Fin r × Fin r) => coeff L ij.1 ij.2)

theorem finite_constants (B : Mat r) (L : Mat r →ₗ[ℂ] Vec k) : (constants B L).Finite :=
  (finite_range _).union (finite_range _)

private theorem fixed_projection (hA : constants B L ⊆ A) {δ : ArithmeticDerivation}
    (hδ : δ ∈ fixing A) {T : Mat r} (ht : δ.mat T = 0) : evaluateAt (L T) δ = 0 := by
  funext i
  change δ (L T i) = 0
  have he : L T i = (coeff L).mulVec (fun ij => T ij.1 ij.2) i := by
    rw [coeff,LinearMap.toMatrix'_mulVec]
    rfl
  rw [he]
  change δ (∑ j, coeff L i j * T j.1 j.2) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have h₁ : δ (coeff L i j) = 0 := hδ _ (hA (.inr ⟨(i,j),rfl⟩))
  have h₂ : δ (T j.1 j.2) = 0 := congrFun (congrFun ht j.1) j.2
  simp [δ.leibniz,h₁,h₂]

private def derivative (M : Mat r) : ArithmeticDerivation →ₗ[ℂ] Mat r where
  toFun δ := δ.mat M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem finrank_of_ker_le {U V W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : U →ₗ[ℂ] V) (g : U →ₗ[ℂ] W) (h : g.ker ≤ f.ker) :
    finrank ℂ f.range ≤ finrank ℂ g.range := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  apply LinearMap.finrank_le_finrank_of_injective (f := g.rangeRestrict.comp s)
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  have hg : s x ∈ g.ker := congrArg Subtype.val (show g.rangeRestrict (s x) = 0 from hx)
  have hf : f.rangeRestrict (s x) = 0 := Subtype.ext (h hg)
  exact (DFunLike.congr_fun hs x).symm.trans hf

private theorem bound_by_map {U E Y : Type}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (S : Submodule ℂ E) (P : E →ₗ[ℂ] Y) (K : Submodule ℂ U) (D : E →ₗ[ℂ] U)
    (hK : ∀ δ ∈ S, D δ ∈ K) (h : ∀ δ ∈ S, D δ = 0 → P δ = 0) :
    finrank ℂ (S.map P) ≤ finrank ℂ K := by
  let f := P.comp S.subtype
  let g := D.comp S.subtype
  have hg : g.range ≤ K := by
    rintro _ ⟨δ, rfl⟩
    exact hK δ.val δ.property
  have hk : g.ker ≤ f.ker := fun δ hd => h δ.val δ.property hd
  have hf : f.range = S.map P := by
    rw [show f = P.comp S.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  exact hf ▸ (finrank_of_ker_le f g hk).trans (Submodule.finrank_mono hg)

private theorem directions_quotient (A : Set ℂ) (X : Mat r) (y : Vec k)
    (hh : H.det ≠ 0) (K : Submodule ℂ (Mat r)) (hK : ∀ δ ∈ fixing A, δ.mat X ∈ K)
    (h : ∀ δ ∈ fixing A, δ.mat X ∈ parabolicSpace a H → evaluateAt y δ = 0) :
    finrank ℂ (directions A y) ≤ (Filtered.rank (parabolicSpace a H) K).toNat := by
  rw [rank_eq_finrank_lowerCoordinates a hh, Int.toNat_natCast]
  refine bound_by_map (fixing A) (evaluateAt y) _ ((lowerCoordinates a H).comp (derivative X))
    (fun δ hδ => ⟨_, hK δ hδ, rfl⟩) ?_
  intro δ hδ hd
  exact h δ hδ ((lowerCoordinates_eq_zero_iff a H _ (isUnit_iff_ne_zero.mpr hh)).mp hd)

/-- Infinitesimal rank of an incidence fiber over the fixed data. -/
theorem directions_rank (hb : B.det ≠ 0) (hh : H.det ≠ 0) (hr : R.det ≠ 0)
    (hl : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (he : ∀ l, step a H l = step a (B * R⁻¹) l)
    (hA : constants B L ⊆ A) (K : Submodule ℂ (Mat r))
    (hK : ∀ δ ∈ fixing A, δ.mat (grade w a H) ∈ K) :
    finrank ℂ (directions A (L (grade w a (B * R⁻¹) - grade w a B))) ≤
      (Filtered.rank (parabolicSpace a H) K).toNat := by
  refine directions_quotient (a := a) A (grade w a H) _ hh K hK ?_
  intro δ hδ hm
  have hB : δ.mat B = 0 := by
    ext i j
    exact hδ _ (hA (.inl ⟨(i,j),rfl⟩))
  have hR := stationary_gauge δ hb hh hr hl he hB hm
  have hC : (B*R⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hb (R.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hr)).ne_zero
  have hv : δ.mat (B*R⁻¹) = 0 := by simp [δ.mat_mul,δ.mat_inv hr,hB,hR]
  apply fixed_projection hA hδ
  rw [δ.mat_sub,fixed_grade δ hb hB,fixed_grade δ hC hv,sub_zero]

end
end ZilberPink.Coordinates.FlagGerm

/-!
# Bounding the variable part of an incidence fiber

The derivative of the grading belongs both to the point space and
to the moving space. It is enough to bound the orbit rank of their intersection.
-/

namespace ZilberPink.Coordinates.FlagGerm

open ArithmeticDerivation Set Module
noncomputable section

variable {ι : Type} {r k : ℕ} {w : ℤ} {a : Fin r → ℤ} {B H R : Mat r}
    {L : Mat r →ₗ[ℂ] Vec k} {A : Set ℂ}

def coefficients (D : Submodule ℂ (Mat r)) : Set ℂ :=
  range (fun u : Fin (finrank ℂ D) × Fin r × Fin r =>
    (finBasis ℂ D u.1).val u.2.1 u.2.2)

theorem finite_coefficients (D : Submodule ℂ (Mat r)) : (coefficients D).Finite :=
  finite_range _

theorem derivative_mem (D : Submodule ℂ (Mat r)) (hD : coefficients D ⊆ A)
    {δ : ArithmeticDerivation} (hd : δ ∈ fixing A) {T : Mat r} (ht : T ∈ D) :
    δ.mat T ∈ D := by
  let Z := fun i => (finBasis ℂ D i).val
  have he : Submodule.span ℂ (range Z) = D := by
    rw [show range Z = range (D.subtype ∘ finBasis ℂ D) from rfl,range_comp,←Submodule.map_span,
      (finBasis ℂ D).span_eq,Submodule.map_top,Submodule.range_subtype]
  have hz (l) : δ.mat (Z l) = 0 := by
    ext i j
    exact hd _ (hD ⟨(l,i,j),rfl⟩)
  rw [←he] at ht ⊢
  exact derivative_mem_span δ hz ht

/-- The fixed space need not have rational generators. Its coefficients
are held fixed together with those of the local chart. -/
theorem directions_rank_relative (D : Submodule ℂ (Mat r)) (Z : ι → Mat r)
    (hb : B.det ≠ 0) (hh : H.det ≠ 0) (hr : R.det ≠ 0)
    (hl : ∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j)
    (he : ∀ l, step a H l = step a (B * R⁻¹) l)
    (hA : constants B L ⊆ A) (hD : coefficients D ⊆ A) (hZ : ∀ l i j, Z l i j ∈ A)
    (hm : grade w a H ∈ Submodule.span ℂ (range Z)) (hd : grade w a H - grade w a B ∈ D) :
    let F := parabolicSpace a H
    let K := Submodule.span ℂ (range Z)
    (finrank ℂ (directions A (L (grade w a (B * R⁻¹) - grade w a B))) : ℤ) ≤
      Filtered.rank F (K ⊓ D) := by
  let F := parabolicSpace a H
  let K := Submodule.span ℂ (range Z)
  have hK (δ : ArithmeticDerivation) (hδ : δ ∈ fixing A) : δ.mat (grade w a H) ∈ D ⊓ K := by
    have hB : δ.mat B = 0 := by
      ext i j
      exact hδ _ (hA (.inl ⟨(i,j),rfl⟩))
    have ht := derivative_mem D hD hδ hd
    rw [δ.mat_sub,fixed_grade δ hb hB,sub_zero] at ht
    refine ⟨ht,derivative_mem_span δ (fun l => ?_) hm⟩
    ext i j
    exact hδ _ (hZ l i j)
  have h₁ := directions_rank hb hh hr hl he hA (D ⊓ K) hK
  have h₂ := Filtered.rank_nonneg F (D ⊓ K)
  change _ ≤ (Filtered.rank F (D ⊓ K)).toNat at h₁
  change _ ≤ Filtered.rank F (K ⊓ D)
  rw [inf_comm K D]
  omega

end
end ZilberPink.Coordinates.FlagGerm

/-!
# Integral grading witnesses and counting on period curves

At a point of orbit loss at least two, use the marked
integer columns spanning the point Lie algebra. Count the
base points, including repeated witnesses and arbitrarily
close parameters.
-/

namespace ZilberPink.Coordinates.FlagGerm

open ArithmeticDerivation IncidenceCount Set Filter
open scoped Topology
noncomputable section
variable {r n k h : ℕ} (N : Submodule ℂ (Mat r)) (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (L : Mat r →ₗ[ℂ] Vec k)
    (z : Fin n → Fin r → Fin r → Fin h) (p : ℕ)

private theorem realizes_append (v : Vec h) (x : Vec k) :
    Realizes N w a B L z p (Fin.append v x ∘ Fin.castAdd k) (Fin.append v x ∘ Fin.natAdd h) ↔
      Realizes N w a B L z p v x := by
  simp only [Function.comp_def,Fin.append_left,Fin.append_right]

/-- The derivative bound controls every complex specialization of
the constructible family, including nonintegral witness columns. -/
def family (hb : B.det ≠ 0) : Family h k p where
  locus := {u | Realizes N w a B L z p (u ∘ Fin.castAdd k) (u ∘ Fin.natAdd h)}
  test := realizes_test N w a B L z p hb
  constants := ((finite_constants B L).union (finite_coefficients N)).toFinset
  bound v x hx := by
    obtain ⟨H,R,hh,hr,hl,hf,hg,hn,hp,rfl⟩ := (realizes_append N w a B L z p v x).mp hx
    let S := (finite_constants B L).union (finite_coefficients N)
    let A := (S.toFinset : Set ℂ) ∪ range v
    have hA : constants B L ⊆ A := fun _ h => .inl (S.mem_toFinset.mpr (.inl h))
    have hD : coefficients N ⊆ A := fun _ h => .inl (S.mem_toFinset.mpr (.inr h))
    have hh' := directions_rank_relative N (columns z v) hb hh hr hl hf hA hD
      (fun u i j => .inr ⟨z u i j,rfl⟩) hg hn
    exact_mod_cast hh'.trans hp

theorem mem_family (hb : B.det ≠ 0) (v : Vec h) (x : Vec k) :
    Fin.append v x ∈ (family N w a B L z p hb).locus ↔ Realizes N w a B L z p v x :=
  realizes_append N w a B L z p v x

private abbrev Indices (r : ℕ) := Fin (r*r) × Fin r × Fin r
def width (r : ℕ) := Fintype.card (Indices r)
def slot (u : Fin (r*r)) (i j : Fin r) : Fin (width r) := Fintype.equivFin (Indices r) (u,i,j)

def entries (Z : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ) (i : Fin (width r)) : ℤ :=
  let v := (Fintype.equivFin (Indices r)).symm i
  Z v.1 v.2.1 v.2.2

theorem columns_entries (Z : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ) :
    columns slot (fun j => (entries Z j:ℂ)) = fun i => (Z i).map (Int.castRingHom ℂ) := by
  funext t i j
  simp [columns,slot,entries]

theorem entries_bound {A : ℝ} (Z : Fin (r*r) → Matrix (Fin r) (Fin r) ℤ)
    (hZ : ∀ i j k, ‖(Z i j k:ℂ)‖ ≤ A) (i : Fin (width r)) : ‖(entries Z i:ℂ)‖ ≤ A := hZ _ _ _

end
end ZilberPink.Coordinates.FlagGerm
