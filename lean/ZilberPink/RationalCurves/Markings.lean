import ZilberPink.RationalCurves.Weights
import ZilberPink.HeckeRatio.Sheets
import ZilberPink.ModularCurves.Families
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Varying discriminant ratios on a rational curve

Mark the ratio of the denominators as a third coordinate. Monodromy
on the lifted curve controls the unmatched values. The parameters
with a Hecke match belong to a countable union of proper closed sets.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

open Set Coordinates ModelObj TriangleCusp AffineLine ModularValuation.RationalImage IncidenceCount
open Polynomial
noncomputable section

variable {f : RationalChart}

def complex (p : Polynomial Coeff) := p.map (algebraMap Coeff ℂ)

theorem complex_eval (p : Polynomial Coeff) (s : ℂ) : (complex p).eval s = aeval s p := by
  rw [complex,eval_map,aeval_def]

def excluded (f : RationalChart) : Finset ℂ :=
  (complex f.R).roots.toFinset ∪ (complex f.T).roots.toFinset

theorem good_iff (h : f.Valid) (s : ℂ) : s ∉ f.excluded ↔ f.Good s := by
  have hr : complex f.R ≠ 0 := by simpa [complex] using h.2.2.1
  have ht : complex f.T ≠ 0 := by simpa [complex] using h.2.2.2.1
  simp [excluded,mem_roots hr,mem_roots ht,IsRoot.def,Good,complex_eval]

private def graph (f : RationalChart) (c s : ℂ) : Vec 3 :=
  ![f.X s+768,f.Y s+768,f.weight s*c]

private theorem regular_graph (h : f.Valid) (c : ℂ) :
    (model f.excluded).RegularInCharts (target 3).M (fun t => into (f.graph c (coord t))) := by
  let P := ![complex f.P + C 768 * complex f.R,complex f.Q + C 768 * complex f.T,complex f.R*C c]
  let R := ![complex f.R,complex f.T,complex f.T]
  have hd (t : ℂ) (ht : t ∉ f.excluded) : ∀ i, (R i).eval t ≠ 0 := by
    obtain ⟨ha,hb⟩ := (good_iff h t).mp ht
    intro i
    fin_cases i <;> simp [R,complex_eval,ha,hb]
  have he (t : Space f.excluded) : fraction P R (coord t) = f.graph c (coord t) := by
    obtain ⟨ha,hb⟩ := (good_iff h _).mp (coord_notMem t)
    funext i
    fin_cases i <;> simp [fraction,graph,X,Y,weight,P,R,complex_eval,add_div,ha,hb]
    ring
  simpa only [he] using regular_fraction f.excluded P R hd

theorem finite_match (h : f.Valid) (hf : f.Free) {N : ℕ} (hn : 0 < N) :
    {s | f.Good s ∧ Correspondence N (f.X s+768) (f.Y s+768)}.Finite := by
  obtain ⟨t,ht,he⟩ := hf N hn
  have hh := finite_level (i:=0) (j:=1) (regular_graph h 0) hn ⟨t,(good_iff h t).mpr ht,he⟩
  exact hh.subset fun s hs => ⟨(good_iff h s).mpr hs.1,hs.2⟩

private theorem finite_value (h : f.Valid) (x : ℂ) :
    {s | f.Good s ∧ f.X s+768 = x}.Finite := by
  have hp : IsCoprime (complex f.P) (complex f.R) :=
    h.1.map (mapRingHom (algebraMap Coeff ℂ))
  have hd : 0 < max (complex f.P).natDegree (complex f.R).natDegree := by
    simpa [complex] using h.2.2.2.2.2
  apply (Polynomial.finite_setOf_isRoot (nonzero_pencil hp hd (x-768))).subset
  rintro s ⟨hs,he⟩
  change (complex f.P - C (x-768) * complex f.R).eval s = 0
  rw [eval_sub,eval_mul,eval_C,complex_eval,complex_eval,sub_eq_zero,←div_eq_iff hs.1]
  exact eq_sub_of_add_eq he

theorem countable (h : f.Valid) (hf : f.Free) (c : ℂ) :
    {s : ℂ | f.Good s ∧ Continuation.Occurs (f.weight s*c) (f.X s+768) (f.Y s+768)}.Countable := by
  let I := regular_graph h c
  let D := I.imageClosure (whole (Space f.excluded))
  have hd : sdim D ≤ 1 := (I.sdim_imageClosure_le _).trans_eq (sdim_whole _)
  have hu := (Continuation.countable_graph D hd 0 1 (.inr 2)).biUnion
    (fun x _ => (finite_value h x).countable)
  have hv := countable_iUnion (fun n : ℕ => (finite_match h hf (Nat.succ_pos n)).countable)
  apply (hv.union hu).mono
  rintro s ⟨hs,ho⟩
  by_cases ha : relatedJ (f.X s+768) (f.Y s+768)
  · obtain ⟨n,hn,he⟩ := ha
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact .inl (mem_iUnion.mpr ⟨n,hs,he⟩)
  have hm : into (f.graph c s) ∈ (D : Set (target 3).X) :=
    subset_closure ⟨AffineLine.of s ((good_iff h s).mpr hs),mem_univ _,rfl⟩
  exact .inr (mem_iUnion₂.mpr ⟨f.X s+768,⟨f.graph c s,hm,rfl,ha,ho⟩,hs,rfl⟩)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

open Polynomial
noncomputable section

theorem algebraic_match {f : RationalChart} (h : f.Valid) (hf : f.Free) {N : ℕ}
    (hn : 0 < N) {s : ℂ} (hs : f.Good s) (he : Correspondence N (f.X s+768) (f.Y s+768)) :
    IsAlgebraic ℚ s := by
  apply algebraic_of_finite_orbit
  apply (finite_match h hf hn).subset
  rintro _ ⟨σ,rfl⟩
  have hv (S : Polynomial Coeff) : aeval (σ s) S = σ (aeval s S) :=
    aeval_algHom_apply σ.toAlgHom s S
  have hw (S T : Polynomial Coeff) :
      aeval (σ s) S / aeval (σ s) T + 768 = σ (aeval s S / aeval s T + 768) := by
    rw [map_add,map_ofNat,map_div₀,hv,hv]
  have hg : f.Good (σ s) := by
    unfold Good
    rw [hv,hv]
    exact ⟨(map_ne_zero σ).mpr hs.1,(map_ne_zero σ).mpr hs.2⟩
  refine ⟨hg,?_⟩
  change Correspondence N (aeval (σ s) f.P / aeval (σ s) f.R + 768)
    (aeval (σ s) f.Q / aeval (σ s) f.T + 768)
  rw [hw,hw]
  exact he.map hn σ.toRingEquiv

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart

/-! # Translation and inversion on the parameter line -/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
open Set Polynomial
noncomputable section
variable {f : RationalChart}

def degree (f : RationalChart) := max f.P.natDegree f.R.natDegree

def translate (f : RationalChart) (a : Coeff) : RationalChart :=
  ⟨taylor a f.P,taylor a f.R,taylor a f.Q,taylor a f.T⟩

theorem Valid.translate (h : f.Valid) (a : Coeff) : (f.translate a).Valid := by
  have hm (p q : Polynomial Coeff) (hc : IsCoprime p q) :
      IsCoprime (taylor a p) (taylor a q) := by
    obtain ⟨u,v,he⟩ := hc
    refine ⟨taylor a u,taylor a v,?_⟩
    rw [←taylor_mul,←taylor_mul,←map_add,he,taylor_one,C_1]
  refine ⟨hm _ _ h.1,hm _ _ h.2.1,?_⟩
  simpa only [RationalChart.translate,ne_eq,taylor_eq_zero,natDegree_taylor] using h.2.2

theorem translate_values (f : RationalChart) (a : Coeff) (s : ℂ) :
    ((f.translate a).Good (s-a) ↔ f.Good s) ∧
    (f.translate a).X (s-a) = f.X s ∧ (f.translate a).Y (s-a) = f.Y s ∧
    (f.translate a).weight (s-a) = f.weight s := by
  have he (p : Polynomial Coeff) : aeval (s-(a:ℂ)) (taylor a p) = aeval s p := by
    rw [taylor_apply,aeval_comp,map_add,aeval_X,aeval_C]
    change aeval (s-a+a) p = _
    rw [sub_add_cancel]
  simp [Good,X,Y,weight,translate,he]

theorem Free.translate (hf : f.Free) (a : Coeff) : (f.translate a).Free := by
  intro N hn
  obtain ⟨s,hs,hh⟩ := hf N hn
  obtain ⟨hu,he,hv,_⟩ := f.translate_values a s
  exact ⟨s-a,hu.mpr hs,by rwa [he,hv]⟩

def reverse (f : RationalChart) : RationalChart :=
  ⟨reflect f.degree f.P,reflect f.degree f.R,reflect f.degree f.Q,reflect f.degree f.T⟩

private theorem degree_reverse {P R : Polynomial Coeff} (h : IsCoprime P R) :
    let d := max P.natDegree R.natDegree
    max (reflect d P).natDegree (reflect d R).natDegree = d := by
  intro d
  have hh (F : Polynomial Coeff) (hf : F.natDegree ≤ d) : (reflect d F).natDegree ≤ d :=
    natDegree_reflect_le.trans (max_le le_rfl hf)
  refine le_antisymm (max_le (hh _ (le_max_left ..)) (hh _ (le_max_right ..))) ?_
  have he (F : Polynomial Coeff) (hf : aeval (0:ℂ) F ≠ 0) : d ≤ (reflect d F).natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self]
    simpa [aeval_def] using hf
  rcases (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Coeff ℂ _ _).mp h 0 with hx|hx
  · exact (he P hx).trans (le_max_left ..)
  exact (he R hx).trans (le_max_right ..)

theorem Valid.reverse (h : f.Valid) : f.reverse.Valid := by
  have he : f.degree = max f.Q.natDegree f.T.natDegree := h.2.2.2.2.1
  unfold Valid RationalChart.reverse
  refine ⟨IncidenceCount.RationalPlaces.coprime_reflect _ _ h.1,?_,
    mt reflect_eq_zero_iff.mp h.2.2.1,mt reflect_eq_zero_iff.mp h.2.2.2.1,?_,?_⟩
  · rw [he]
    exact IncidenceCount.RationalPlaces.coprime_reflect _ _ h.2.1
  · exact (degree_reverse h.1).trans (by rw [he,degree_reverse h.2.1];exact he)
  exact h.2.2.2.2.2.trans_eq (degree_reverse h.1).symm

theorem reverse_values (h : f.Valid) {s : ℂ} (hs : s ≠ 0) :
    (f.reverse.Good s⁻¹ ↔ f.Good s) ∧ f.reverse.X s⁻¹ = f.X s ∧
    f.reverse.Y s⁻¹ = f.Y s ∧ f.reverse.weight s⁻¹ = f.weight s := by
  letI := invertibleOfNonzero hs
  have hd := pow_ne_zero f.degree hs
  have he (p : Polynomial Coeff) (hp : p.natDegree ≤ f.degree) :
      aeval s⁻¹ (reflect f.degree p) = aeval s p / s^f.degree :=
    (eq_div_iff hd).mpr (eval₂_reflect_mul_pow (algebraMap Coeff ℂ) s f.degree p hp)
  have hh : max f.Q.natDegree f.T.natDegree ≤ f.degree := h.2.2.2.2.1.ge
  simp only [Good,X,Y,weight,reverse,he _ (le_max_left ..),he _ (le_max_right ..),
    he _ ((le_max_left ..).trans hh),he _ ((le_max_right ..).trans hh)]
  simp [hs,div_div_div_cancel_right₀ hd]

theorem Free.reverse (hf : f.Free) (h : f.Valid) : f.reverse.Free := by
  intro N hn
  obtain ⟨s,hs⟩ := (((finite_match h hf hn).union f.excluded.finite_toSet).insert 0).exists_notMem
  simp only [mem_insert_iff,mem_union,mem_setOf_eq,Finset.mem_coe,not_or] at hs
  have hv := (good_iff h s).mp hs.2.2
  obtain ⟨ht,hu,hw,_⟩ := reverse_values h hs.1
  exact ⟨s⁻¹,ht.mpr hv,by rw [hu,hw];exact fun he => hs.2.1 ⟨hv,he⟩⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.RationalChart
