import ZilberPink.RationalCurves.Weights
import ZilberPink.HeckeRatio.Absorption

/-!
# Degree of the common parameter field

For fixed polynomials, adjoin their coefficients and then a root of
the pencil giving the first value. The extension degree is bounded
independently of the parameter.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
open Set Polynomial ModularValuation.RationalImage
noncomputable section

def coefficients (p : Polynomial Coeff) : Finset ℂ := p.support.image (fun i => (p.coeff i:ℂ))

private theorem lift_chart (L : IntermediateField ℚ ℂ) (p : Polynomial Coeff)
    (h : ∀ x ∈ coefficients p, x ∈ L) :
    ∃ P : Polynomial L, P.map (algebraMap L ℂ) = p.map (algebraMap Coeff ℂ) := by
  apply (mem_lifts _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro i
  rw [coeff_map]
  by_cases hi : p.coeff i = 0
  · rw [hi,map_zero]
    exact ⟨0,map_zero _⟩
  exact ⟨⟨_,h _ (Finset.mem_image.mpr ⟨i,mem_support_iff.mpr hi,rfl⟩)⟩,rfl⟩

theorem extension {f : RationalChart} (hc : IsCoprime f.P f.R) (hf : 0 < max f.P.natDegree f.R.natDegree) :
    ∃ D : ℕ, ∀ (K : IntermediateField ℚ ℂ) [NumberField K] {s : ℂ},
      f.Good s → f.X s ∈ K → ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L),
        K ≤ L ∧ Module.finrank ℚ L ≤ D*Module.finrank ℚ K ∧
        s ∈ L ∧ f.Y s ∈ L ∧ f.weight s ∈ L := by
  classical
  let T : Finset (Polynomial Coeff) := {f.P,f.R,f.Q,f.T}
  let S := T.biUnion coefficients
  let F := IntermediateField.adjoin ℚ (S : Set ℂ)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    intro a ha
    obtain ⟨p,_,hi⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    exact (mem_algebraicClosure_iff.mp (p.coeff i).property).isIntegral)
  let d := max f.P.natDegree f.R.natDegree
  refine ⟨Module.finrank ℚ F*d,fun K _ {s} hs hx => ?_⟩
  let E := F ⊔ K
  have : NumberField E := NumberField.of_module_finite ℚ E
  have hE (p) (hp : p ∈ T) (x) (he : x ∈ coefficients p) : x ∈ E :=
    (show F ≤ E from le_sup_left) (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.mpr ⟨p,hp,he⟩))
  obtain ⟨P,hp⟩ := lift_chart E f.P (hE _ (by simp [T]))
  obtain ⟨R,hr⟩ := lift_chart E f.R (hE _ (by simp [T]))
  let x : E := ⟨f.X s,(show K ≤ E from le_sup_right) hx⟩
  let U := P-C x*R
  have hu : U ≠ 0 := by
    have hn := IncidenceCount.nonzero_pencil (hc.map (mapRingHom (algebraMap Coeff ℂ)))
      (by simpa using hf) (f.X s)
    intro hz
    apply hn
    have he := congrArg (Polynomial.map (algebraMap E ℂ)) hz
    simpa only [U,Polynomial.map_sub,Polynomial.map_mul,map_C,hp,hr,Polynomial.map_zero] using he
  have hv : U.natDegree ≤ d := by
    have h₁ : P.natDegree = f.P.natDegree := by simpa using congrArg natDegree hp
    have h₂ : R.natDegree = f.R.natDegree := by simpa using congrArg natDegree hr
    exact (natDegree_sub_le _ _).trans (max_le_max h₁.le ((natDegree_C_mul_le _ _).trans h₂.le))
  have he : aeval s U = 0 := by
    unfold U
    rw [map_sub,map_mul,aeval_C,←eval_map_algebraMap,←eval_map_algebraMap,hp,hr,
      eval_map_algebraMap,eval_map_algebraMap]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hs.1).symm
  have hi : IsIntegral E s := (show IsAlgebraic E s from ⟨U,hu,he⟩).isIntegral
  obtain ⟨L,hL,hle,hsm,hd⟩ :=
    Energy.Characters.Equation.field_of_root (minpoly.monic hi) (minpoly.aeval E s)
  have hm (p) (ha : p ∈ T) : aeval s p ∈ L := by
    obtain ⟨q,hq⟩ := lift_chart L p (fun a hb => hle (hE p ha a hb))
    rw [←eval_map_algebraMap,←hq,eval_map_algebraMap]
    let z : L := ⟨s,hsm⟩
    rw [show s = algebraMap L ℂ z from rfl,aeval_algebraMap_apply_eq_algebraMap_eval]
    exact (q.eval z).property
  refine ⟨L,hL,le_sup_right.trans hle,?_,hsm,
    L.div_mem (hm _ (by simp [T])) (hm _ (by simp [T])),
    L.div_mem (hm _ (by simp [T])) (hm _ (by simp [T]))⟩
  rw [mul_right_comm]
  exact hd.trans (Nat.mul_le_mul (IntermediateField.finrank_sup_le F K)
    ((natDegree_le_of_dvd (minpoly.dvd E s he) hu).trans hv))

def Represents (f : RationalChart) (x y : ℂ) : Prop :=
  ∃ s, f.Good s ∧ f.X s+768 = x ∧ f.Y s+768 = y

theorem field_pair {f : RationalChart} (hc : IsCoprime f.P f.R) (hf : 0 < max f.P.natDegree f.R.natDegree) :
    ∃ D : ℕ, ∀ {x y : ℂ}, IsAlgebraic ℚ x → f.Represents x y →
      ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K),
        Module.finrank ℚ K ≤ D*(minpoly ℚ x).natDegree ∧ x ∈ K ∧ y ∈ K := by
  obtain ⟨D,hD⟩ := extension hc hf
  refine ⟨D,?_⟩
  rintro x y hx ⟨t,ht,he,rfl⟩
  let K := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : NumberField K := NumberField.of_module_finite ℚ K
  have hi := IntermediateField.mem_adjoin_simple_self ℚ x
  have hm : f.X t ∈ K := by
    rw [eq_sub_of_add_eq he]
    exact K.sub_mem hi (K.natCast_mem 768)
  obtain ⟨L,hL,hk,hl,_,hy,_⟩ := hD K ht hm
  exact ⟨L,hL,by rwa [←IntermediateField.adjoin.finrank hx.isIntegral],hk hi,L.add_mem hy (L.natCast_mem 768)⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

/-! # Passing between classical and shifted rational functions -/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
open Polynomial IncidenceCount
noncomputable section

private theorem shift_degree (P R : Polynomial Coeff) (c : Coeff) :
    max (P-C c*R).natDegree R.natDegree = max P.natDegree R.natDegree := by
  have h (p : Polynomial Coeff) (a : Coeff) :
      max (p-C a*R).natDegree R.natDegree ≤ max p.natDegree R.natDegree :=
    max_le ((natDegree_sub_le ..).trans (max_le_max le_rfl (natDegree_C_mul_le ..))) (le_max_right ..)
  refine (h P c).antisymm ?_
  have he := h (P-C c*R) (-c)
  rwa [map_neg,neg_mul,sub_neg_eq_add,sub_add_cancel] at he

private theorem lift_ratio (r : InvariantRatio) (hr : 0 < r.degree) :
    ∃ P R : Polynomial Coeff, IsCoprime P R ∧ R ≠ 0 ∧
      max P.natDegree R.natDegree = r.degree ∧
      ∀ s x : ℂ, r.value s x ↔ aeval s R ≠ 0 ∧ aeval s P / aeval s R+768 = x := by
  have lift (p : Polynomial ℂ) (h : ∀ i, IsAlgebraic ℚ (p.coeff i)) :
      ∃ q : Polynomial Coeff, q.map (algebraMap Coeff ℂ) = p :=
    (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr fun i =>
      ⟨⟨_,mem_algebraicClosure_iff.mpr (h i)⟩,rfl⟩)
  obtain ⟨P,hp⟩ := lift _ r.num_alg
  obtain ⟨R,hq⟩ := lift _ r.den_alg
  have hd : max P.natDegree R.natDegree = r.degree := by
    rw [InvariantRatio.degree,←hp,←hq,natDegree_map,natDegree_map]
  have hc : IsCoprime P R := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed Coeff ℂ]
    intro z
    have he := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mp r.coprime z
    rw [←eval_map_algebraMap,←eval_map_algebraMap,hp,hq]
    simpa using he
  have hn : R ≠ 0 := by
    intro hz
    rw [hz] at hc hd
    rw [natDegree_eq_zero_of_isUnit (hc.isUnit_of_dvd (dvd_zero _)),natDegree_zero,max_self] at hd
    omega
  refine ⟨P-C 768*R,R,?_,hn,(shift_degree ..).trans hd,fun s x => ?_⟩
  · obtain ⟨a,b,he⟩ := hc
    exact ⟨a,b+a*C 768,by rw [show a*(P-C 768*R)+(b+a*C 768)*R=a*P+b*R by ring,he]⟩
  simp only [InvariantRatio.value,←hp,←hq,eval_map_algebraMap,map_sub,map_mul,aeval_C]
  by_cases hs : aeval s R = 0
  · simp [hs]
  rw [sub_div,mul_div_cancel_right₀ _ hs,map_ofNat,sub_add_cancel]
  exact and_congr_right fun _ => eq_comm

theorem chart (r v : InvariantRatio) (h : 0 < r.degree) (h' : 0 < v.degree) :
    ∃ f : RationalChart, IsCoprime f.P f.R ∧ 0 < max f.P.natDegree f.R.natDegree ∧
      (r.degree = v.degree → f.Valid) ∧ ∀ x y, f.Represents x y ↔ ∃ t, r.value t x ∧ v.value t y := by
  obtain ⟨p,q,hp,hq,hd,hr⟩ := lift_ratio r h
  obtain ⟨u,w,hu,hw,hb,hv⟩ := lift_ratio v h'
  refine ⟨⟨p,q,u,w⟩,hp,h.trans_eq hd.symm,
    fun he => ⟨hp,hu,hq,hw,hd.trans (he.trans hb.symm),h.trans_eq hd.symm⟩,fun x y => ?_⟩
  simp only [hr,hv,Represents,Good,X,Y]
  exact exists_congr fun _ => ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
