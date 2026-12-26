import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import ZilberPink.Spectrum.Local.Entries
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Completing an archimedean price

Entrywise approximation in each fixed format determines a unique
limit by the Hölder bound. Applying the price laws to simultaneous
approximations gives the same laws on complex arrays.

See OpenAI, *Adelic comparison for tensors and Hodge filtrations*,
§A9 for continuous extension to the local field.
-/

namespace ZilberPink.Spectrum.Local.Price
open LocalNorm Filter
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
  {σ : K →+* ℂ} {q : ℝ} (P : Price (archimedean (ι := ι) σ) q)

theorem holder (A : Raw ι K) (u v : A.Index → K) :
    dist (P.val {A with val := u}) (P.val {A with val := v}) ≤
      (Fintype.card A.Index : ℝ)^(1-q) * (Real.sqrt (∑ x, ‖σ (u x) - σ (v x)‖^2))^q := by
  have bound (s t : A.Index → K) :
      P.val {A with val := s} - P.val {A with val := t} ≤
        (Fintype.card A.Index : ℝ)^(1-q) * (Real.sqrt (∑ x, ‖σ (s x) - σ (t x)‖^2))^q := by
    have h := P.add A (s-t) t
    rw [sub_add_cancel] at h
    refine (sub_le_iff_le_add.mpr h).trans ?_
    simpa only [archimedean_norm,Pi.sub_apply,map_sub] using P.upper {A with val := s-t}
  rw [Real.dist_eq,abs_sub_le_iff]
  exact ⟨bound u v, by simpa only [norm_sub_rev] using bound v u⟩

private def array (A : Raw ι ℂ) (u : A.Index → K) : Raw ι K := ⟨A.site,u⟩

private theorem approx_scalar (hd : DenseRange σ) (z : ℂ) :
    ∃ u : ℕ → K, Tendsto (fun n => σ (u n)) atTop (nhds z) := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (hd z)
  choose u hu using hf
  exact ⟨u,by simpa only [hu] using ht⟩

private def Approximates (σ : K →+* ℂ) (A : Raw ι ℂ) (u : ℕ → A.Index → K) :=
  ∀ x, Tendsto (fun n => σ (u n x)) atTop (nhds (A.val x))

omit [Fintype ι] [DecidableEq ι] in
private theorem approximate (hd : DenseRange σ) (A : Raw ι ℂ) :
    ∃ u, Approximates σ A u := by
  choose f hf using fun x => approx_scalar hd (A.val x)
  exact ⟨fun n x => f x n, hf⟩

private theorem dist_limit (hq : 0 < q) {B : Type*} {l : Filter B} (A : Raw ι ℂ)
    {u v : B → A.Index → K}
    (hu : ∀ x, Tendsto (fun n => σ (u n x)) l (nhds (A.val x)))
    (hv : ∀ x, Tendsto (fun n => σ (v n x)) l (nhds (A.val x))) :
    Tendsto (fun n => dist (P.val (array A (u n))) (P.val (array A (v n)))) l (nhds 0) := by
  have hs := tendsto_finsetSum Finset.univ (fun x _ => ((hu x).sub (hv x)).norm.pow 2)
  have ht := (hs.sqrt.rpow_const (Or.inr hq.le)).const_mul ((Fintype.card A.Index : ℝ)^(1-q))
  simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,
    Real.sqrt_zero,Real.zero_rpow hq.ne',mul_zero] at ht
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => P.holder (array A (u n)) (u n) (v n)) ht

private theorem exists_limit (hq : 0 < q) (hd : DenseRange σ) (A : Raw ι ℂ) :
    ∃ z : ℝ, ∀ u, Approximates σ A u →
      Tendsto (fun n => P.val (array A (u n))) atTop (nhds z) := by
  obtain ⟨u,hu⟩ := approximate hd A
  have hc : CauchySeq (fun n => P.val (array A (u n))) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0,←prod_atTop_atTop_eq]
    exact P.dist_limit hq A (fun x => (hu x).comp tendsto_fst) (fun x => (hu x).comp tendsto_snd)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨z,fun v hv => hz.congr_dist (P.dist_limit hq A hu hv)⟩

/-- Extend a local price along any dense complex embedding. -/
theorem exists_completion (hq : 0 < q) (hd : DenseRange σ) :
    ∃ Q : Price (archimedean (ι := ι) (RingHom.id ℂ)) q,
      ∀ A : Raw ι K, Q.val (A.mapField σ) = P.val A := by
  choose f hf using P.exists_limit hq hd
  have hm (A : Raw ι K) : f (A.mapField σ) = P.val A :=
    tendsto_nhds_unique (hf _ (fun _ => A.val) (fun _ => tendsto_const_nhds)) tendsto_const_nhds
  refine ⟨⟨f,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,hm⟩
  · intro A
    obtain ⟨u,hu⟩ := approximate hd A
    exact ge_of_tendsto' (hf _ _ hu) (fun _ => P.nonneg _)
  · intro A x
    obtain ⟨u,hu⟩ := approximate hd A
    exact le_of_tendsto_of_tendsto' ((hu x).norm.rpow_const (Or.inr hq.le))
      (hf _ _ hu) (fun n => P.lower (array A (u n)) x)
  · intro A
    obtain ⟨u,hu⟩ := approximate hd A
    have hs := tendsto_finsetSum Finset.univ (fun x _ => (hu x).norm.pow 2)
    have ht := (hs.sqrt.rpow_const (Or.inr hq.le)).const_mul ((Fintype.card A.Index : ℝ)^(1-q))
    exact le_of_tendsto_of_tendsto' (hf _ _ hu) ht (fun n => P.upper (array A (u n)))
  · have he : (Raw.one : Raw ι K).mapField σ = Raw.one := by simp [Raw.mapField,Raw.one]
    rw [←he,hm,P.one]
  · rintro A B ⟨e,he⟩
    obtain ⟨u,hu⟩ := approximate hd B
    let v (n) (x : A.Index) := u n (fun i => e i (x i))
    have hv : Approximates σ A v := fun x => by rw [he]; exact hu _
    exact tendsto_nhds_unique_of_eventuallyEq (hf A _ hv) (hf B _ hu)
      (.of_forall fun _ => P.relabel ⟨e,fun _ => rfl⟩)
  · intro A B
    obtain ⟨u,hu⟩ := approximate hd A
    obtain ⟨v,hv⟩ := approximate hd B
    let w n := ((array A (u n)).times (array B (v n))).val
    have hw : Approximates σ (A.times B) w := by
      intro x
      simp only [w,Raw.times,array,map_mul]
      exact (hu _).mul (hv _)
    exact tendsto_nhds_unique_of_eventuallyEq (hf _ _ hw) ((hf _ _ hu).mul (hf _ _ hv))
      (.of_forall fun n => P.times (array A (u n)) (array B (v n)))
  · intro A c
    obtain ⟨u,hu⟩ := approximate hd A
    obtain ⟨v,hv⟩ := approx_scalar hd c
    let B := {A with val := fun x => c * A.val x}
    have hw : Approximates σ B (fun n x => v n * u n x) := by
      intro x
      simpa only [B,map_mul] using hv.mul (hu x)
    exact tendsto_nhds_unique_of_eventuallyEq (hf _ _ hw)
      ((hv.norm.rpow_const (Or.inr hq.le)).mul (hf _ _ hu))
      (.of_forall fun n => P.scale (array A (u n)) (v n))
  · intro A a b
    obtain ⟨u,hu⟩ := approximate hd {A with val := a}
    obtain ⟨v,hv⟩ := approximate hd {A with val := b}
    have hw : Approximates σ {A with val := a+b} (fun n => u n + v n) := by
      intro x
      simpa only [Pi.add_apply,map_add] using (hu x).add (hv x)
    exact le_of_tendsto_of_tendsto' (hf _ _ hw) ((hf _ _ hu).add (hf _ _ hv))
      (fun n => P.add (array A (u n)) (u n) (v n))
  · intro A i b
    obtain ⟨u,hu⟩ := approximate hd A
    have hw : Approximates σ (mask A i b) (fun n x => if b (x i) then u n x else 0) := by
      intro x
      by_cases h : b (x i)
      · simpa [mask,h] using hu x
      simp [mask,h]
    exact le_of_tendsto_of_tendsto' (hf _ _ hw) (hf _ _ hu) (fun n => P.project (array A (u n)) i b)

def completion (hq : 0 < q) (hd : DenseRange σ) : Price (archimedean (ι := ι) (RingHom.id ℂ)) q :=
  (P.exists_completion hq hd).choose

@[simp] theorem completion_val (hq : 0 < q) (hd : DenseRange σ) (A : Raw ι K) :
    (P.completion hq hd).val (A.mapField σ) = P.val A :=
  (P.exists_completion hq hd).choose_spec A

theorem continuous_val (Q : Price (archimedean (ι := ι) (RingHom.id ℂ)) q) (hq : 0 < q)
    (A : Raw ι ℂ) : Continuous (fun u : A.Index → ℂ => Q.val {A with val := u}) := by
  refine continuous_iff_continuousAt.mpr fun u => tendsto_iff_dist_tendsto_zero.mpr ?_
  exact Q.dist_limit hq {A with val := u} (fun x => (continuous_apply x).tendsto u)
    (fun _ => tendsto_const_nhds)

theorem completion_unique (hq : 0 < q) (hd : DenseRange σ)
    (Q : Price (archimedean (ι := ι) (RingHom.id ℂ)) q)
    (hQ : ∀ A : Raw ι K, Q.val (A.mapField σ) = P.val A) : Q = P.completion hq hd := by
  let B := P.completion hq hd
  have he : Q.val = B.val := by
    funext A
    obtain ⟨u,hu⟩ := approximate hd A
    have ht : Tendsto (fun n x => σ (u n x)) atTop (nhds A.val) := tendsto_pi_nhds.mpr hu
    exact tendsto_nhds_unique_of_eventuallyEq (((Q.continuous_val hq A).tendsto _).comp ht)
      (((B.continuous_val hq A).tendsto _).comp ht) (.of_forall fun n =>
        (hQ (array A (u n))).trans (P.completion_val hq hd (array A (u n))).symm)
  change Q = B
  generalize B = D at he ⊢
  cases Q; cases D; cases he; rfl

end
end ZilberPink.Spectrum.Local.Price

/-!
## Character dependence of complex prices

The Hölder bound is independent of the price. Approximation of
the entries therefore gives uniform convergence over the entire
space of characters.
-/

namespace ZilberPink.Spectrum.Local
open Filter LocalNorm NumberField
noncomputable section
variable {K : Type*} [Field K]

/-- Rational combinations of one and any nonreal image are dense. -/
theorem dense_embedding [NumberField K] [IsTotallyComplex K] (σ : K →+* ℂ) : DenseRange σ := by
  obtain ⟨b,hb⟩ : ∃ b, (σ b).im ≠ 0 := by
    by_contra! h
    apply IsTotallyComplex.complexEmbedding_not_isReal σ
    rw [ComplexEmbedding.isReal_iff]
    ext1 x
    change star (σ x) = σ x
    apply Complex.ext <;> simp [h]
  let g (p : ℝ × ℝ) := (p.1 : ℂ) + (p.2 : ℂ) * σ b
  have hc : Continuous g := by unfold g; fun_prop
  have hs : Function.Surjective g := by
    intro z
    refine ⟨(z.re - (z.im / (σ b).im) * (σ b).re,z.im / (σ b).im),?_⟩
    apply Complex.ext <;> simp only [g,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_add,
      sub_zero,sub_add_cancel,div_mul_cancel₀ _ hb]
  have hr : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  refine (hs.denseRange.comp (hr.prodMap hr) hc).mono ?_
  rintro _ ⟨⟨x,y⟩,rfl⟩
  exact ⟨(x:K) + (y:K)*b, by simp [g]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : K →+* ℂ} {q : ℝ}

theorem Price.continuous_completion {X : Type*} [TopologicalSpace X]
    (P : X → Price (archimedean (ι := ι) σ) q)
    (hc : ∀ A : Raw ι K, Continuous (fun x => (P x).val A))
    (hq : 0 < q) (hd : DenseRange σ) (A : Raw ι ℂ) :
    Continuous (fun x => ((P x).completion hq hd).val A) := by
  obtain ⟨u,hu⟩ := approximate hd A
  have hs := tendsto_finsetSum Finset.univ (fun i _ => ((hu i).const_sub (A.val i)).norm.pow 2)
  have ht := (hs.sqrt.rpow_const (Or.inr hq.le)).const_mul ((Fintype.card A.Index : ℝ)^(1-q))
  simp only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero,
    Real.sqrt_zero,Real.zero_rpow hq.ne',mul_zero] at ht
  have hl : TendstoUniformly (fun n x => (P x).val (array A (u n)))
      (fun x => ((P x).completion hq hd).val A) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn x
    rw [←(P x).completion_val hq hd]
    exact (((P x).completion hq hd).holder A A.val (fun i => σ (u n i))).trans_lt hn
  exact hl.continuous (Eventually.of_forall fun n => hc (array A (u n))).frequently

theorem continuous_weighted_completion [Nonempty ι] (σ : K →+* ℂ) (hd : DenseRange σ)
    (f : Tensor ι K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) (hq : 0 < q) (hq' : q ≤ 1)
    (A : Raw ι ℂ) :
    Continuous (fun ψ : Character (r (cost f (archimedean σ) q)) =>
      ((weightedPrice f hf _ hq hq' ψ (archimedean_mask σ)).completion hq hd).val A) :=
  Price.continuous_completion (fun ψ => weightedPrice f hf _ hq hq' ψ (archimedean_mask σ))
    Character.continuous_eval hq hd A

end
end ZilberPink.Spectrum.Local
