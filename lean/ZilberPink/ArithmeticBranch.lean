import ZilberPink.TupleSpecialization
import ZilberPink.AALDescent
import ZilberPink.SpinPermuteTilt
import ZilberPink.PeriodExcessRows
import ZilberPink.FrameSpecialization

/-!
# Arithmetic specialization along an immersed analytic branch
-/

namespace ZilberPink.ArithmeticBranch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Specialization
private abbrev K := ↥(algebraicClosure ℚ ℂ)
private abbrev Pol (n : ℕ) := MvPolynomial (Fin n) K
variable {n d : ℕ}

private theorem continuous_eval (q : Polynomial (Pol n)) :
    Continuous (fun z : Vec n × ℂ => q.eval₂ (value z.1) z.2) := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun _ _ =>
    ((continuous_value _).comp continuous_fst).mul (continuous_snd.pow _)

/-- The root at zero cannot split near a specialization.
Lower vanishing coefficients persist, and a nonvanishing one stays nonzero. -/
private theorem root_isolated (a : Vec n) (q : Polynomial (Pol n)) (k : ℕ)
    (hk : value a (q.coeff k) ≠ 0) :
    ∀ᶠ z : Vec n × ℂ in 𝓝 (a,0), Specialization.Specializes a z.1 → q.eval₂ (value z.1) z.2 = 0 → z.2 = 0 := by
  have h (p : Polynomial (Pol n)) (hp : value a (p.coeff 0) ≠ 0) :
      ∀ᶠ z : Vec n × ℂ in 𝓝 (a,0), Specialization.Specializes a z.1 → p.eval₂ (value z.1) z.2 = 0 → z.2 = 0 := by
    have hn : p.eval₂ (value a) 0 ≠ 0 := by simpa using hp
    filter_upwards [(continuous_eval p).continuousAt.eventually_ne hn] with z hz _ he
    exact (hz he).elim
  induction k generalizing q with
  | zero => exact h q hk
  | succ k ih =>
    by_cases hc : value a (q.coeff 0) = 0
    swap
    · exact h q hc
    have hh := ih q.divX (by rwa [Polynomial.coeff_divX])
    filter_upwards [hh] with z hz hs he
    have ht : value z.1 (q.coeff 0) = 0 := hs _ hc
    rw [←Polynomial.divX_mul_X_add q,Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_X,
      Polynomial.eval₂_C,ht,add_zero] at he
    exact (mul_eq_zero.mp he).elim (hz hs) id

private theorem line_equation (v : Fin n → K) (p : Pol n) : ∃ q : Polynomial (Pol n),
    ∀ (y : Vec n) (t : ℂ), value (y + t • (fun i => (v i : ℂ))) p = q.eval₂ (value y) t := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C (MvPolynomial.C c),by simp [value]⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,fun y t => by rw [map_add,hP,hQ,Polynomial.eval₂_add]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    refine ⟨P * (Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.C (v i))),?_⟩
    intro y t
    rw [map_mul,hP,Polynomial.eval₂_mul,Polynomial.eval₂_add,Polynomial.eval₂_mul]
    simp [value]

private theorem line_isolated (a v : Vec n) (hv : ∀ i, IsAlgebraic ℚ (v i))
    (p : Pol n) (hp : value (a + v) p ≠ 0) :
    ∀ᶠ z : Vec n × ℂ in 𝓝 (a,0), Specialization.Specializes a z.1 → value (z.1 + z.2 • v) p = 0 → z.2 = 0 := by
  obtain ⟨q,hq⟩ := line_equation (fun i => ⟨v i,mem_algebraicClosure_iff.mpr (hv i)⟩) p
  change ∀ y t, value (y + t • v) p = q.eval₂ (value y) t at hq
  have hn : ∃ k, value a (q.coeff k) ≠ 0 := by
    by_contra! he
    apply hp
    rw [←one_smul ℂ v,hq,Polynomial.eval₂_eq_sum_range]
    simp [he]
  obtain ⟨k,hk⟩ := hn
  simpa only [hq] using root_isolated a q k hk

private theorem transverse (a : Vec n) {p : Pol n} (hp : p ≠ 0)
    (H : Submodule ℂ (Vec n)) (hH : H ≠ ⊤) :
    ∃ v : Vec n, (∀ i, IsAlgebraic ℚ (v i)) ∧ v ∉ H ∧ value (a + v) p ≠ 0 := by
  have hm : MvPolynomial.map (algebraMap K ℂ) p ≠ 0 := fun h =>
    hp (MvPolynomial.map_injective _ (algebraMap K ℂ).injective (h.trans (map_zero _).symm))
  obtain ⟨z,hz⟩ := (PrimeChart.frequently_eval_ne hm a).exists
  have ht : value (a + (z-a)) p ≠ 0 := by
    rw [show a + (z-a) = z by abel]
    simpa only [value,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq_eval_map] using hz
  have hc : Continuous (fun v => value (a + v) p) := (continuous_value p).comp (continuous_const.add continuous_id)
  have hn : ∃ᶠ v in 𝓝 (z-a), v ∉ H := not_eventually.mp fun h =>
    hH (H.eq_top_of_nonempty_interior' ⟨_,mem_interior_iff_mem_nhds.mpr h⟩)
  obtain ⟨u,hu,he⟩ := (hn.and_eventually (hc.continuousAt.eventually_ne ht)).exists
  obtain ⟨v,hv,ha,_⟩ := mem_closure_iff_nhds.mp (algebraic_dense u) _
    ((H.closed_of_finiteDimensional.isOpen_compl.eventually_mem hu).and (hc.continuousAt.eventually_ne he))
  exact ⟨v,ha,hv⟩

/-- In codimension one, supplement the parameter by translation along
an algebraic transverse line. Root isolation forces the translation
parameter to vanish on every nearby specialization. -/
private theorem hypersurface {f : Vec d → Vec (d+1)}
    (ha : AnalyticAt ℂ f 0) (hi : Injective (fderiv ℂ f 0))
    {p : Pol (d+1)} (hp : p ≠ 0) (he : ∀ᶠ t in 𝓝 0, value (f t) p = 0)
    {U : Set (Vec d)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (f 0), Specialization.Specializes (f 0) y → ∃ t ∈ U, f t = y := by
  let H := (fderiv ℂ f 0).toLinearMap.range
  have hH : H ≠ ⊤ := by
    intro h
    have hh : Module.finrank ℂ H = Module.finrank ℂ (Vec d) := LinearMap.finrank_range_of_inj hi
    rw [h,finrank_top] at hh
    simp only [Module.finrank_pi,Fintype.card_fin] at hh
    omega
  obtain ⟨v,hv,hv',hz⟩ := transverse (f 0) hp H hH
  let g := fun z : Vec d × ℂ => f z.1 + z.2 • v
  have hc : ContinuousAt g (0,0) :=
    (ha.continuousAt.comp_of_eq continuousAt_fst rfl).add (continuousAt_snd.smul continuousAt_const)
  have ht : Tendsto (fun z : Vec d × ℂ => (g z,-z.2)) (𝓝 (0,0)) (𝓝 (f 0,0)) := by
    simpa only [g,zero_smul,add_zero,neg_zero] using (hc.prodMk continuousAt_snd.neg).tendsto
  rw [←PathCover.SpinSlice.parallel_open rfl ha hi hv',eventually_map]
  filter_upwards [ht.eventually (line_isolated (f 0) v hv p hz),
    (continuous_fst.tendsto ((0 : Vec d),(0 : ℂ))).eventually (he.and hU)] with z h₁ h₂ hs
  have hu : -z.2 = 0 := h₁ hs (by simpa [g,neg_smul] using h₂.1)
  exact ⟨z.1,h₂.2,by simp [neg_eq_zero.mp hu]⟩

open PeriodExcess

/-- Nearby arithmetic specializations lie on the specified branch,
even at points shared with other branches of the polynomial loci.
One relation is required for each ordered selection of d+1
coordinates. The selections may repeat coordinates. -/
theorem near_specializes {f : Vec d → Vec n}
    (ha : AnalyticAt ℂ f 0) (hi : Injective (fderiv ℂ f 0))
    (he : ∀ π : Fin (d+1) → Fin n, ∃ p : MvPolynomial (Fin (d+1)) (algebraicClosure ℚ ℂ),
      p ≠ 0 ∧ ∀ᶠ t in 𝓝 0, value (f t ∘ π) p = 0)
    {U : Set (Vec d)} (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 (f 0), Specialization.Specializes (f 0) y → ∃ t ∈ U, f t = y := by
  obtain ⟨q,hq⟩ := exists_select (fderiv ℂ f 0).toLinearMap hi
  have ha' {k : ℕ} (π : Fin k → Fin n) : AnalyticAt ℂ (select π ∘ f) 0 :=
    ((select π).analyticAt _).comp ha
  have hd {k : ℕ} (π : Fin k → Fin n) : fderiv ℂ (select π ∘ f) 0 = (select π).comp (fderiv ℂ f 0) :=
    ((select π).hasFDerivAt.comp 0 ha.differentiableAt.hasFDerivAt).fderiv
  obtain ⟨M,W,hW,hinj⟩ := exists_injective_projection (ha' q) (by rw [hd]; exact hq)
  have hcoord (i : Fin n) : ∀ᶠ y in 𝓝 (f 0), Specialization.Specializes (f 0) y →
      ∃ t ∈ U ∩ W, f t i = y i ∧ select q (f t) = select q y := by
    let π : Fin (d+1) → Fin n := Fin.cons i q
    have htail (u v : Vec n) (h : select π u = select π v) : select q u = select q v := by
      funext j
      exact congrFun h j.succ
    have hk : Injective (fderiv ℂ (select π ∘ f) 0) := by
      rw [hd]
      exact fun _ _ h => hq (htail _ _ h)
    obtain ⟨p,hp,hh⟩ := he π
    have hm := hypersurface (ha' π) hk hp hh (inter_mem hU hW)
    filter_upwards [((select π).continuous.tendsto (f 0)).eventually hm] with y hy hs
    obtain ⟨t,ht,ht'⟩ := hy (Fuchsian.Infinitesimal.Equations.specializes_proj π hs)
    exact ⟨t,ht,congrFun ht' 0,htail _ _ ht'⟩
  filter_upwards [eventually_all.mpr hcoord] with y hy hs
  cases isEmpty_or_nonempty (Fin n) with
  | inl hn => exact ⟨0,mem_of_mem_nhds hU,funext fun i => (hn.false i).elim⟩
  | inr hn =>
    obtain ⟨t,ht,_,ht'⟩ := hy (Classical.choice hn) hs
    refine ⟨t,ht.1,funext fun i => ?_⟩
    obtain ⟨s,hs',he',hs''⟩ := hy i hs
    have ht'' : t = s := hinj ht.2 hs'.2 (congrArg M (ht'.trans hs''.symm))
    rwa [ht'']

end
end ZilberPink.ArithmeticBranch
