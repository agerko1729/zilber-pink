import ZilberPink.ModularCusp.Shifts
import ZilberPink.PointSliceAffine

/-!
# A family of four modular invariants with a common pole
-/

/-!
## An example on a double cover of the line

Let `v² (x³+1) = 1`. The four modular invariants form an
arithmetic progression with step `1+v`. Since `xv` tends to
zero at infinity, the limiting shifts are zero, one, two and
three. The finiteness theorem applies without a choice of square root.
-/

namespace ZilberPink.Legendre.ModularValuation.CubicShifts
open Set Filter Topology Coordinates TriangleCusp AffineLine ModelObj
open HeckeExcess.Orbit (jClasses)
noncomputable section

private abbrev A := target 4

def family (x v : ℂ) : (target 4).X := into (fun i => x + (i.val:ℂ)*(1+v))

private def x (p : A.X) := tupleJ p 0
private def v (p : A.X) := tupleJ p 1 - x p - 1

@[simp] private theorem x_family (s w : ℂ) : x (family s w) = s := by
  simp [x,family,tupleJ_into]

@[simp] private theorem v_family (s w : ℂ) : v (family s w) = w := by
  simp [v,x,family,tupleJ_into]

private def locus : Set A.X :=
  {p | v p ^ 2 * (x p ^ 3 + 1) = 1 ∧ ∀ i, tupleJ p i = x p + (i.val:ℂ)*(1+v p)}

private theorem family_mem {s w : ℂ} (h : w^2 * (s^3 + 1) = 1) : family s w ∈ locus := by
  refine ⟨by simpa using h,?_⟩
  intro i
  rw [x_family,v_family,family,tupleJ_into]

open MvPolynomial in
private theorem closed_locus : IsClosed locus := by
  let V : PrimeChart.Pol 4 := X 1 - X 0 - 1
  have h (P : PrimeChart.Pol 4) : IsClosed {p : A.X | eval (tupleJ p) P = 0} :=
    AffinePrincipal.closed_zero 1 one_ne_zero P
  have h₁ := h (V^2*(X 0 ^ 3 + 1)-1)
  have h₂ (i : Fin 4) := h (X i - (X 0 + C (i.val:ℂ)*(1+V)))
  simp only [V,map_sub,map_add,map_pow,map_mul,map_one,eval_X,eval_C,sub_eq_zero] at h₁ h₂
  unfold locus
  rw [setOf_and,setOf_forall]
  exact h₁.inter (isClosed_iInter h₂)

private theorem finite_fiber (s : ℂ) : {p ∈ locus | x p = s}.Finite := by
  have hf : {z : ℂ | z^2 = (s^3 + 1)⁻¹}.Finite := by
    apply (Polynomial.finite_setOf_isRoot
      (Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < 2) (s^3+1)⁻¹)).subset
    intro z hz
    simpa only [Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,sub_eq_zero] using hz
  apply (hf.image (family s)).subset
  rintro p ⟨hp,rfl⟩
  refine ⟨v p,eq_inv_of_mul_eq_one_left hp.1,?_⟩
  exact (congrArg into (funext hp.2).symm).trans (AffinePrincipal.into_back 1 p)

variable {C : Subvariety A.X}

private theorem dimension (hc : (C : Set A.X) ⊆ locus) : sdim C ≤ 1 := by
  let g := AffinePrincipal.sliceCoord_regular (1 : PrimeChart.Pol 4) one_ne_zero 0
  rw [←g.dimension_of_finite_fiberIn C (fun y => (finite_fiber (coord y)).subset
    (fun _ h => ⟨hc h.1,congrArg coord h.2⟩)),←AffineLine.sdim_whole ∅]
  exact (sdim_strictMono (AffineLine.smooth ∅).1).monotone (le_whole _)

private theorem escapes (hc : (C : Set A.X) ⊆ locus) (hn : (C : Set A.X).Infinite) :
    ∃ l : Filter A.X,l.NeBot ∧ (∀ᶠ p in l,p ∈ (C : Set A.X)) ∧ Tendsto (fun p => ‖x p‖) l atTop := by
  let f := AffinePrincipal.sliceCoord (1 : PrimeChart.Pol 4) one_ne_zero 0
  let g := AffinePrincipal.sliceCoord_regular (1 : PrimeChart.Pol 4) one_ne_zero 0
  rcases g.finite_or_cofinite_image (sdim_whole ∅).le C.isClosed with hf | hf
  · exfalso
    apply hn
    apply (hf.biUnion (fun y _ => finite_fiber (coord y))).subset
    exact fun p hp => mem_iUnion₂.mpr ⟨f p,⟨p,hp,rfl⟩,hc hp,rfl⟩
  obtain ⟨B,hB⟩ := (hf.image (fun y => ‖coord y‖)).bddAbove
  let l := comap (fun p : (C : Set A.X) => ‖x p.val‖) atTop
  have : l.NeBot := by
    refine comap_neBot_iff_frequently.mpr (frequently_atTop.mpr fun b => ?_)
    obtain ⟨n,hn⟩ := exists_nat_gt (max b B)
    let y := AffineLine.of (F:=∅) (n:ℂ) (by simp)
    have hy : y ∈ f '' (C : Set A.X) := by
      by_contra he
      exact ((le_max_right ..).trans_lt hn).not_ge (by simpa [y] using hB ⟨y,he,rfl⟩)
    obtain ⟨p,hp,he⟩ := hy
    have hp' : x p = (n:ℂ) := congrArg coord he
    exact ⟨n,(le_max_left ..).trans hn.le,⟨p,hp⟩,by simp [hp']⟩
  exact ⟨map Subtype.val l,inferInstance,eventually_map.mpr (.of_forall Subtype.property),
    tendsto_map'_iff.mpr tendsto_comap⟩

private theorem cusp (hc : (C : Set A.X) ⊆ locus) (hn : (C : Set A.X).Infinite) :
    JShiftPole C := by
  obtain ⟨l,hne,hC,hx⟩ := escapes hc hn
  have hv : Tendsto (fun p => (x p)⁻¹) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp hx
  have hsq : Tendsto (fun p => (x p*v p)^2) l (𝓝 0) := by
    have ht := hv.div ((hv.pow 3).const_add 1) (by norm_num)
    rw [zero_div] at ht
    refine ht.congr' ?_
    filter_upwards [hC,hx.eventually (eventually_gt_atTop 0)] with p hp h₀
    have he := (hc hp).1
    have h' := norm_pos_iff.mp h₀
    have hh : x p ^ 3 + 1 ≠ 0 := right_ne_zero_of_mul (he.symm ▸ one_ne_zero)
    change (x p)⁻¹ / (1 + (x p)⁻¹^3) = (x p*v p)^2
    rw [show 1 + (x p)⁻¹^3 = (x p ^ 3 + 1) / x p ^ 3 by field_simp]
    field_simp
    linear_combination -he
  have hlim : Tendsto (fun p => x p*v p) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_pow,Real.sqrt_sq (norm_nonneg _),norm_zero,Real.sqrt_zero] using hsq.norm.sqrt
  let c := fun i : Fin 4 => (i.val:ℚ)
  have hi : Function.Injective c := fun _ _ hh => Fin.ext (Nat.cast_injective hh)
  refine ⟨l,hne,hC,AsymptoticShifts.of_base hi hx (fun i => ?_)⟩
  have hh := hlim.const_mul (i.val:ℂ)
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hC] with p hp
  rw [(hc hp).2 i]
  simp only [c,Rat.cast_natCast]
  ring

private theorem finite_locus : {p ∈ locus | (jClasses p).ncard ≤ 2}.Finite := by
  letI := A.M.noetherian
  letI := A.M.t1
  have ht (C : Subvariety A.X) (hc : C ∈ maximalMembers (inside locus)) :
      {p ∈ (C : Set A.X) | (jClasses p).ncard ≤ 2}.Finite := by
    by_cases h : (C : Set A.X).Finite
    · exact h.subset (fun _ hp => hp.1)
    apply ((cusp hc.1 h).finite_drops (dimension hc.1)).subset
    rintro p ⟨hp,hr⟩
    exact ⟨hp,by omega⟩
  apply ((finite_maximalMembers_inside closed_locus).biUnion ht).subset
  rintro p ⟨hp,hr⟩
  obtain ⟨C,hC,hpC⟩ := exists_maximal_inside closed_locus (Z:=ZilberPink.point p) (singleton_subset_iff.mpr hp)
  exact mem_iUnion₂.mpr ⟨C,hC,hpC rfl,hr⟩

/-- Only finitely many parameters leave at most two non-CM isogeny classes. -/
theorem finite_parameters :
    {p : ℂ × ℂ | p.2^2*(p.1^3 + 1) = 1 ∧ (jClasses (family p.1 p.2)).ncard ≤ 2}.Finite := by
  apply (finite_locus.image (fun p => (x p,v p))).subset
  rintro ⟨s,w⟩ ⟨hs,hw⟩
  exact ⟨family s w,⟨family_mem hs,hw⟩,by simp⟩

theorem exists_parameter {s : ℂ} (hs : s^3+1 ≠ 0) : ∃ w : ℂ, w^2*(s^3+1) = 1 := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (s^3+1)⁻¹ (by decide : 0 < 2)
  exact ⟨w,by rw [hw,inv_mul_cancel₀ hs]⟩

theorem finite_tuples :
    {u : Fin 4 → ℂ | (∃ s w : ℂ, w^2*(s^3+1) = 1 ∧ ∀ i,u i = s+(i.val:ℂ)*(1+w)) ∧
      (jClasses (into u)).ncard ≤ 2}.Finite := by
  apply (finite_locus.image tupleJ).subset
  rintro u ⟨⟨s,w,h,hu⟩,hr⟩
  have he : into u = family s w := congrArg into (funext hu)
  exact ⟨into u,⟨he.symm ▸ family_mem h,hr⟩,tupleJ_into u⟩

/-- Over the first coordinate there is no rational choice of the second parameter. -/
theorem no_rational_section (P Q : Polynomial ℂ) (hQ : Q ≠ 0) :
    P^2*(Polynomial.X^3+1) ≠ Q^2 := by
  intro he
  have hn := he.symm ▸ pow_ne_zero 2 hQ
  have hd := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow] at hd
  have hr : (Polynomial.X^3+1 : Polynomial ℂ).natDegree = 3 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp),Polynomial.natDegree_X_pow]
  rw [hr] at hd
  omega

theorem exceptional_zero :
    (-1:ℂ)^2*(0^3+1) = 1 ∧ (jClasses (family 0 (-1))).ncard ≤ 2 := by
  refine ⟨by norm_num,le_trans ?_ (by decide : 1 ≤ 2)⟩
  have ht : jClasses (family 0 (-1)) ⊆ {{j : Fin 4 | ∃ n,0 < n ∧ CM.Correspondence n 0 0}} := by
    rintro _ ⟨i,_,rfl⟩
    simp [family,tupleJ_into]
  simpa using ncard_le_ncard ht

end
end ZilberPink.Legendre.ModularValuation.CubicShifts
