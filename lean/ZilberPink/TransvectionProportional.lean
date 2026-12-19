import ZilberPink.TransvectionCoincident
import ZilberPink.TransvectionPair
import ZilberPink.SmoothPeriod

/-!
# Coincident elliptic branch sets give a one-dimensional orbit
-/

namespace ZilberPink.Legendre.Parameter

open Set Filter Coordinates AffineLine
open scoped Topology
noncomputable section
variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}

theorem branches_eq_iff (ha : a ≠ 0) (hc : c ≠ 0) :
    branches a b = branches c d ↔ c = a ∧ d = b ∨ c = -a ∧ d = 1-b := by
  constructor
  · intro he
    have ht := congrArg (fun s : Finset ℂ => (s : Set ℂ)) he
    simp only [branches,Finset.coe_insert,Finset.coe_singleton,Set.pair_eq_pair_iff,
      div_eq_div_iff ha hc] at ht
    rcases ht with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · have he : c = a := by linear_combination h₁ - h₀
      left
      refine ⟨he,mul_right_cancel₀ ha ?_⟩
      rw [he] at h₀
      linear_combination h₀
    have he : c = -a := by linear_combination h₁ - h₀
    right
    refine ⟨he,mul_right_cancel₀ ha ?_⟩
    rw [he] at h₀
    linear_combination h₀
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · rfl
  unfold branches
  rw [neg_div_neg_eq,sub_sub_cancel,div_neg,neg_div,Finset.pair_comm]

theorem Affine.period_pos (hf : A.Affine) : 0 < A.variation.data.p (whole (Space P)) := by
  obtain ⟨a,b,ha,hA⟩ := hf
  obtain ⟨z⟩ := (inferInstance : Nonempty (Space P))
  let W := emptyVariation (model P) 1
  have hp : a*(-b/a)+b = 0 := by rw [mul_div_cancel₀ _ ha,neg_add_cancel]
  have hW : ∀ᶠ t in 𝓝 (-b/a), ∀ h : t ∉ P, of t h ∈ W.patch z :=
    Eventually.of_forall fun _ _ => mem_univ _
  exact (loop_of_branch ha hA (Or.inl hp) hW z).positive_period (smooth _)

theorem Affine.pair_period (hf : A.Affine) (B : Parameter (model P)) :
    (A.variation.directSum B.variation rfl).data.p (whole (Space P)) = 1 := by
  have hp := hf.period_pos.trans_le
    ((A.variation.directSum_quotient_left B.variation rfl).representation.period_le (smooth _) _)
  have hu := ((A.variation.directSum B.variation rfl).period_le_sdim _).trans (sdim_whole P).le
  omega

private theorem pair_rank_of_same {x : Space P}
    (h : A.charts.value x x = B.charts.value x x) :
    (A.variation.directSum B.variation rfl).pointOrbitRank x = A.variation.pointOrbitRank x := by
  apply A.variation.directSum_orbit_of_intertwines B.variation rfl x 1
  intro t _
  rw [RationalChange.one_l,one_mul,mul_one,show A.variation.H x x = B.variation.H x x from
    congrArg UpperCharts.splitting h]
  rfl

private theorem picked_flip {z : ℂ} (h : z.re < 0) :
    (Patch.pick z).value z = (Patch.pick (1-z)).value (1-z) := by
  have hr : 1 < (1-z).re := by simp only [Complex.sub_re,Complex.one_re]; linarith
  have hu : ¬ (1-z).re < 0 := not_lt.mpr (zero_le_one.trans hr.le)
  simp only [Patch.pick,if_pos h,if_neg hu,if_pos hr]
  change tau (T z) = tau (T (1-(1-z)))
  rw [sub_sub_cancel]

theorem domain_of_same_branches (ha : a ≠ 0) (hA : ∀ x, A.f x = a * coord x + b)
    (hc : c ≠ 0) (hB : ∀ x, B.f x = c * coord x + d) (he : branches a b = branches c d) :
    (A.variation.directSum B.variation rfl).data.a (whole (Space P)) = 1 := by
  let V := A.variation.directSum B.variation rfl
  have hf : A.Affine := ⟨a,b,ha,hA⟩
  have hlow := V.period_le_domain (whole (Space P))
  rw [hf.pair_period B] at hlow
  apply le_antisymm _ hlow
  obtain ⟨i,hi⟩ := sheet_available ha hA (-1)
  have hz : (A.f i).re < 0 := by
    by_contra h
    change Patch.pick (A.f i) = Patch.pick (-1) at hi
    simp [Patch.pick,h] at hi
    split_ifs at hi
  have hn := A.near ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz)
  obtain ⟨x,hx,hh,_,hr⟩ := V.exists_maxima_near (smooth _) (Y := whole _) (mem_univ i) hn
  have hval : A.charts.value x x = B.charts.value x x := by
    change (Patch.pick (A.f x)).value (A.f x) = (Patch.pick (B.f x)).value (B.f x)
    rcases (branches_eq_iff ha hc).mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [hA,hB,h₁,h₂]
    have ht : B.f x = 1 - A.f x := by rw [hA,hB,h₁,h₂]; ring
    rw [ht]
    exact picked_flip hh
  rw [← hr,pair_rank_of_same hval]
  exact ((A.variation.domain_isGreatest _).2 ⟨x,hx,rfl⟩).trans
    (A.variation.domain_le_one_low_rank (by decide) _)

end
end ZilberPink.Legendre.Parameter
