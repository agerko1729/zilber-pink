import ZilberPink.GlobalCounts.Depth

/-!
# Monomials in independent scales

A scale is a family of nonzero complex numbers indexed by the sample.
Rational independence of the depth classes ensures that every convergent
monomial of nonzero weight, even with a common-parameter coefficient,
decays faster than reciprocal powers of the height. Dependence instead
gives an integral linear combination bounded up to a parameter-dependent
shift and a logarithmic error.
-/

namespace ZilberPink.Coordinates.Depth
open Filter Set
open scoped Topology
noncomputable section
variable {I A : Type} {h : ℕ}

abbrev Weight (h : ℕ) := Fin h → ℤ

def monomial (ν : Weight h) (z : Fin h → ℂˣ) : ℂ := ∏ j, (z j : ℂ)^ν j

theorem monomial_ne (ν : Weight h) (z : Fin h → ℂˣ) : monomial ν z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (z j).ne_zero

theorem monomial_sub (ν μ : Weight h) (z : Fin h → ℂˣ) :
    monomial (ν-μ) z = monomial ν z / monomial μ z := by
  unfold monomial
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ => zpow_sub₀ (z j).ne_zero _ _

theorem monomial_div (ν : Weight h) (z w : Fin h → ℂˣ) :
    monomial ν (z/w) = monomial ν z / monomial ν w := by
  simp only [monomial,Pi.div_apply,Units.val_div_eq_div_val,div_zpow,Finset.prod_div_distrib]

structure Scales (s : Sample I A) (h : ℕ) where
  y : I → Fin h → ℂˣ
  independent : LinearIndependent ℚ (fun j => s.val (fun i => (y i j : ℂ)))

namespace Scales
variable {s : Sample I A} (P : Scales s h)
  {f g : I → ℂ} {ν μ : Weight h}

def depths (j : Fin h) := s.val (fun i => (P.y i j : ℂ))
def space := Submodule.span ℚ (range P.depths)

/-- Equality of samples is used only on a filter member. No modulus of
continuity is required of the scalar depending on the common parameter. -/
def Term (f : I → ℂ) (ν : Weight h) : Prop :=
  ∃ c : A → ℂ, ∀ᶠ i in (s.L : Filter I), f i = c (s.a i) * monomial ν (P.y i)

theorem common (c : A → ℂ) : P.Term (c ∘ s.a) 0 :=
  ⟨c,.of_forall fun _ => by simp [monomial]⟩

theorem div (hf : P.Term f ν) (hg : P.Term g μ) : P.Term (fun i => f i / g i) (ν-μ) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a/b,?_⟩
  filter_upwards [ha,hb] with i ha hb
  simp only [ha,hb,monomial_sub,Pi.div_apply,mul_div_mul_comm]

theorem val_monomial (ν : Weight h) :
    s.val (fun i => monomial ν (P.y i)) = ∑ j, (ν j : ℚ) • P.depths j := by
  unfold monomial
  rw [show s.val _ = ∑ j, s.val (fun i => (P.y i j : ℂ)^ν j) from
    s.val_prod (fun j => .of_forall fun i => zpow_ne_zero _ (P.y i j).ne_zero)]
  exact Finset.sum_congr rfl fun j _ => s.val_zpow _ _

theorem val_term (hf : P.Term f ν) (hn : ∀ᶠ i in (s.L : Filter I), f i ≠ 0) :
    s.val f = ∑ j, (ν j : ℚ) • P.depths j := by
  obtain ⟨c,hc⟩ := hf
  have ht : ∀ᶠ i in (s.L : Filter I), (c ∘ s.a) i ≠ 0 := by
    filter_upwards [hc,hn] with i he hn
    exact left_ne_zero_of_mul (he ▸ hn)
  rw [s.val_congr hc]
  exact (s.val_mul ht (.of_forall fun i => monomial_ne ν (P.y i))).trans
    (by rw [s.val_common,zero_add,P.val_monomial])

theorem mem (hf : P.Term f ν) : s.val f ∈ P.space := by
  by_cases h : s.val f = 0
  · rw [h]; exact P.space.zero_mem
  rw [P.val_term hf (s.val_nonzero h)]
  exact P.space.sum_mem (fun i _ => P.space.smul_mem _ (Submodule.subset_span (mem_range_self i)))

theorem flat {v : ℂ} (hf : P.Term f ν) (hn : ν ≠ 0) (hv : Tendsto f s.L (𝓝 v)) :
    s.Flat f ∧ v = 0 := by
  by_cases he : ∀ᶠ i in (s.L : Filter I), f i = 0
  · have h : s.Flat f := by
      intro n
      filter_upwards [he, s.growth.eventually (eventually_ge_atTop 1)] with i hi hr
      rw [hi,norm_zero]
      positivity
    exact ⟨h,tendsto_nhds_unique hv (Sample.Flat.zero s h)⟩
  apply s.val_bounded _ hv
  intro h
  rw [P.val_term hf (Ultrafilter.eventually_not.mpr he)] at h
  have hν := Fintype.linearIndependent_iff.mp P.independent (fun j => (ν j:ℚ)) h
  exact hn (funext fun j => Int.cast_eq_zero.mp (hν j))

def Carries {p : ℕ} (u : I → Vec p) : Prop := ∀ j, ∃ ν, P.Term (fun i => u i j) ν

theorem center {v : ℂ} (hf : P.Term f ν) (hv : Tendsto f s.L (𝓝 v)) :
    P.Term (fun i => f i - v) ν := by
  by_cases h : ν = 0
  · obtain ⟨c,hc⟩ := hf
    exact ⟨fun x => c x - v, hc.mono fun i hi => by simp [hi,h,monomial]⟩
  rw [(P.flat hf h hv).2]
  simpa only [sub_zero] using hf

/-- A diagonal eigenfunction on an actual neighborhood preserves the
monomial form on samples even for arbitrarily large rescalings. -/
theorem homogeneous {b : ℕ} {u : I → Vec b} (hu : Tendsto u s.L (𝓝 0))
    {w : Fin b → Weight h} (hw : ∀ j, P.Term (fun i => u i j) (w j))
    {Q : Vec b → ℂ} {U : Set (Vec b)} (hU : U ∈ 𝓝 0)
    (he : ∀ x ∈ U, ∀ y ∈ U, ∀ z : Fin h → ℂˣ, (∀ j, y j = monomial (w j) z * x j) →
      Q y = monomial ν z * Q x) : P.Term (Q ∘ u) ν := by
  classical
  choose c hc using hw
  let T := {i | u i ∈ U ∧ ∀ j, u i j = c j (s.a i) * monomial (w j) (P.y i)}
  have hT : T ∈ (s.L : Filter I) := (hu.eventually hU).and (eventually_all.mpr hc)
  have hp (i j : I) (hi : i ∈ T) (hj : j ∈ T) (ha : s.a i = s.a j) :
      Q (u i) = Q (u j) / monomial ν (P.y j) * monomial ν (P.y i) := by
    let z := P.y i / P.y j
    have hz (l) : u i l = monomial (w l) z * u j l := by
      rw [hi.2,hj.2,ha,show z = P.y i / P.y j from rfl,monomial_div]
      field_simp [monomial_ne]
    rw [he _ hj.1 _ hi.1 z hz, show z = P.y i / P.y j from rfl,monomial_div]
    ring
  have h (a : A) : ∃ c : ℂ, ∀ i ∈ T, s.a i = a → Q (u i) = c * monomial ν (P.y i) := by
    by_cases h : ∃ j ∈ T, s.a j = a
    · obtain ⟨j,hj,ha⟩ := h
      exact ⟨_,fun i hi he => hp i j hi hj (he.trans ha.symm)⟩
    exact ⟨0,fun i hi he => (h ⟨i,hi,he⟩).elim⟩
  choose v hv using h
  exact ⟨v, (show ∀ᶠ i in (s.L : Filter I), i ∈ T from hT).mono fun i hi => hv _ _ hi rfl⟩

/-- Each new scale has depth outside the span of all earlier scales. -/
theorem adjoin (hf : s.val f ∉ P.space) :
    ∃ Q : Scales s (h+1), (∃ μ, Q.Term f μ) ∧
      ∀ g ν, P.Term g ν → ∃ μ, Q.Term g μ := by
  classical
  let z i : ℂˣ := if hi : f i = 0 then 1 else Units.mk0 (f i) hi
  have hz : (fun i => (z i : ℂ)) =ᶠ[(s.L : Filter I)] f := by
    filter_upwards [s.val_nonzero (fun h => hf (h.symm ▸ P.space.zero_mem))] with i h
    simp [z,h]
  let y : I → Fin (h+1) → ℂˣ := fun i => Fin.cons (z i) (P.y i)
  have he : (fun j => s.val (fun i => (y i j : ℂ))) = Fin.cons (s.val f) P.depths := by
    funext j
    induction j using Fin.cases with
    | zero => exact s.val_congr hz
    | succ j => rfl
  have hi : LinearIndependent ℚ (fun j => s.val (fun i => (y i j : ℂ))) := by
    rw [he,linearIndependent_finCons]
    exact ⟨P.independent,hf⟩
  let Q : Scales s (h+1) := ⟨y,hi⟩
  refine ⟨Q,⟨Fin.cons 1 0,fun _ => 1,?_⟩,?_⟩
  · filter_upwards [hz] with i hi
    rw [monomial,Fin.prod_univ_succ]
    simpa [Q,y] using hi.symm
  intro g ν hg
  obtain ⟨c,hc⟩ := hg
  refine ⟨Fin.cons 0 ν,c,?_⟩
  filter_upwards [hc] with i hi
  rw [monomial,Fin.prod_univ_succ]
  simpa [Q,y,monomial] using hi

end Scales

variable {k : ℕ}

private theorem clear (q : Fin k → ℚ) :
    ∃ (u : ℚ) (b : Fin k → ℤ), u ≠ 0 ∧ ∀ i, u * q i = (b i : ℚ) := by
  let n := ∏ i, (q i).den
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).pos.ne')
  have he (i : Fin k) : ∃ b : ℤ, (n:ℚ)*q i = b := by
    obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    change n = _ at hd
    have hh : q i * ((q i).den:ℚ) = (q i).num :=
      (eq_div_iff (Nat.cast_ne_zero.mpr (q i).pos.ne')).mp (Rat.num_div_den _).symm
    refine ⟨(q i).num*d,?_⟩
    rw [hd,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,←hh]
    ring
  choose b hb using he
  exact ⟨n,b,Nat.cast_ne_zero.mpr hn,hb⟩

theorem Sample.resonance (s : Sample I A) {t : I → Vec k}
    (h : ¬ LinearIndependent ℚ (fun j => s.val (fun i => t i j))) :
    ∃ (b : Weight k) (v : A → ℝ) (D : ℝ), b ≠ 0 ∧ 0 ≤ D ∧
      ∀ᶠ i in (s.L : Filter I), |(∑ j, (b j : ℝ)*Real.log ‖t i j‖) - v (s.a i)| ≤ D * Real.log (s.r i) := by
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,hc,j,hj⟩ := h
  obtain ⟨u,b,hu,hb⟩ := clear c
  have hn : b ≠ 0 := fun he => mul_ne_zero hu hj (by simp [hb,he])
  let f := fun i => ∑ j, (b j:ℝ)*Real.log ‖t i j‖
  have hf : f = ∑ j, (b j : ℚ) • (fun i => Real.log ‖t i j‖) := by
    ext i
    simp only [Finset.sum_apply,Pi.smul_apply,Rat.smul_def,Rat.cast_intCast,f]
  have hz : s.proj f = 0 := by
    rw [hf,map_sum]
    simp only [map_smul,← hb,mul_smul,← Finset.smul_sum]
    exact (congrArg (u • ·) hc).trans (smul_zero _)
  obtain ⟨v,D,hD,h⟩ := (Submodule.Quotient.mk_eq_zero s.strips).mp hz
  exact ⟨b,v,D,hn,hD,h⟩

theorem Scales.outside {s : Sample I A} (P : Scales s h) {t : I → Vec k}
    (hi : LinearIndependent ℚ (fun j => s.val (fun i => t i j))) (hk : h < k) :
    ∃ j, s.val (fun i => t i j) ∉ P.space := by
  by_contra! H
  letI : FiniteDimensional ℚ P.space := FiniteDimensional.span_of_finite _ (finite_range P.depths)
  have hle : Submodule.span ℚ (range (fun j => s.val (fun i => t i j))) ≤ P.space :=
    Submodule.span_le.mpr (range_subset_iff.mpr H)
  have hh := Submodule.finrank_mono hle
  change _ ≤ Module.finrank ℚ (Submodule.span ℚ (range P.depths)) at hh
  rw [finrank_span_eq_card hi,finrank_span_eq_card (show LinearIndependent ℚ P.depths from P.independent),
    Fintype.card_fin,Fintype.card_fin] at hh
  exact hk.not_ge hh

end
end ZilberPink.Coordinates.Depth
