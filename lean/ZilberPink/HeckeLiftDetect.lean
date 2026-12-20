import ZilberPink.HeckeLiftCertificate
import ZilberPink.HeckeLiftSheet

/-!
# Extracting one branch on a full correspondence graph

Countability of the integral matrices and holomorphic uniqueness
suffice here. The retained branch agrees with actual points of
the curve on an uncountable set.
-/

namespace ZilberPink.Legendre.HeckeLift

open Set Function Coordinates AffineLine HeckeDrive HeckeNull
open TriangleCusp (js)
noncomputable section

theorem analytic_count {U : Set ℂ} (hc : IsPreconnected U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (h : ¬ ∀ z ∈ U, f z = 0) : ({z | f z = 0} ∩ U).Countable := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hc with he | he
  · exact (h (fun _ hz => he hz)).elim
  exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (isDiscrete_of_codiscreteWithin he)

theorem value_fiber {A : Set ℂ} (hA : A.Countable) : {z | 0 < z.im ∧ value z ∈ A}.Countable := by
  have hh (a : ℂ) : ({z | value z - a = 0} ∩ {z | 0 < z.im}).Countable := by
    refine analytic_count (convex_halfSpace_im_gt 0).isPreconnected
      (fun _ hz => (analytic_value hz).sub analyticAt_const) ?_
    intro he
    obtain ⟨z,hz,hz'⟩ := exists_value (a+1)
    simpa [hz'] using he z hz
  refine (hA.biUnion (fun a _ => hh a)).mono ?_
  exact fun z hz => mem_iUnion₂.mpr ⟨value z,hz.2,sub_self _,hz.1⟩

variable {S : ModelObj} {f : Fin 4 → S.X → Space twice} {Y Z : Subvariety S.X}

def Mate (f : Fin 4 → S.X → Space twice) (Z : Subvariety S.X) : Prop :=
  ∀ x ∈ (Z : Set S.X), PeriodMatch (coord (f 2 x)) (coord (f 3 x))

namespace Chart

variable (L : Chart f Y)

abbrev Indices := Fin L.m × Fin L.m

def traces (Z : Subvariety S.X) (i : L.Indices) (p : Param) :=
  {z ∈ L.U | ∃ x ∈ (Z : Set S.X), pair f x = ![value z,value (run p z)] ∧
    value (along (L.branch i.1) p z) = js f x 2 ∧ value (along (L.branch i.2) p z) = js f x 3}

def Detects (Z : Subvariety S.X) (i : L.Indices) (p : Param) : Prop :=
  p ∈ L.A ∧ ¬ (L.traces Z i p).Countable ∧ Drives L.U (L.branch i.1) (L.branch i.2) p

theorem detect {n : ℕ} {p : Param} (hp : p ∈ L.A) (hr : Rational p) (ho : OnSheet n p)
    (hz : Z ≤ Y) (hc : Carries f Z n) (hm : Mate f Z) : ∃ i, L.Detects Z i p := by
  obtain ⟨_,_,B,hB,he⟩ := hc
  let D (i : L.Indices) (A : CM.MatZ) := {z ∈ L.traces Z i p | det (integralMap A) ≠ 0 ∧
    Relates (integralMap A) (along (L.branch i.1) p z) (along (L.branch i.2) p z)}
  have hall (z : ℂ) (hU : z ∈ L.U) (hn : value z ∉ B) : ∃ i A, z ∈ D i A := by
    obtain ⟨t,ht,ht'⟩ := ho.2 z (L.posU _ hU)
    obtain ⟨x,hx,hx'⟩ := he t ht (by rw [ht'];exact hn)
    have hl : (z,run p z) ∈ L.U ×ˢ L.V := ⟨hU,(L.maps _ hp).2 hU⟩
    have hk := L.covers _ hl x (hz hx) (hx'.trans ht')
    obtain ⟨i,hi⟩ := hk 2 (.inl rfl)
    obtain ⟨j,hj⟩ := hk 3 (.inr rfl)
    obtain ⟨k,hk,hh⟩ := (IsogenyHeight.periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mp (hm _ hx)
    have hd : CM.Correspondence k (value (L.branch i (z,run p z))) (value (L.branch j (z,run p z))) := by
      rw [hi,hj];exact hh
    obtain ⟨A,hA,hA'⟩ := integralMap_of_correspondence hk (L.positive _ _ hl) (L.positive _ _ hl) hd
    exact ⟨(i,j),A,⟨hU,x,hx,hx'.trans ht',hi,hj⟩,hA,hA'⟩
  have hex : ∃ i A, ¬ (D i A).Countable := by
    by_contra! h
    letI : Countable CM.MatZ := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
    have hn := (value_fiber hB.countable).union (countable_iUnion fun i => countable_iUnion (h i))
    obtain ⟨z,hz',hU⟩ := (hn.dense_compl ℂ).exists_mem_open L.openU L.neU
    obtain ⟨i,A,hh⟩ := hall z hU (fun he => hz' (.inl ⟨L.posU _ hU,he⟩))
    exact hz' (.inr (mem_iUnion₂.mpr ⟨i,A,hh⟩))
  obtain ⟨i,A,hA⟩ := hex
  have ha := analytic_along (L.analytic i.1) L.posU (L.maps _ hp).2
  have hb := analytic_along (L.analytic i.2) L.posU (L.maps _ hp).2
  let M := integralMap A
  let F := fun z => along (L.branch i.2) p z * denom M (along (L.branch i.1) p z) -
    (M 0 * along (L.branch i.1) p z + M 1)
  have hF : AnalyticOnNhd ℂ F L.U := fun z h => ((hb z h).mul ((analyticAt_const.mul (ha z h)).add analyticAt_const)).sub
    ((analyticAt_const.mul (ha z h)).add analyticAt_const)
  have h₀ : ∀ z ∈ L.U, F z = 0 := by
    by_contra hh
    refine hA ((analytic_count L.connU hF hh).mono ?_)
    exact fun _ h => ⟨sub_eq_zero.mpr h.2.2,h.1.1⟩
  have hd : det M ≠ 0 := by
    intro he
    exact hA (countable_empty.mono (fun _ h => (h.2.1 he).elim))
  exact ⟨i,hp,fun he => hA (he.mono (fun _ h => h.1)),hr,ho.1,M,rational_integralMap _,hd,
    fun z h => sub_eq_zero.mp (h₀ z h)⟩

end Chart
end
end ZilberPink.Legendre.HeckeLift
