import ZilberPink.ACOLocal
import ZilberPink.GenericRootProduct

/-!
# A parameter where finitely many holomorphic graphs suffice

The vertical bound and a lower bound away from the divisor give
local compactness. Preparation and generic splitting use only
the finitely many equations at one central fiber.
-/

namespace ZilberPink.Coordinates.Radial

open ComplexGerms Filter Set Weierstrass RootElimination
open scoped Topology

variable {d m : ℕ} {S : Set (Vec d × ℂ)} {D : Vec d × ℂ → ℂ}

private theorem generic_cover {c : Vec d → Vec m} {a : Vec d} (hc : AnalyticAt ℂ c a) (w : ℂ) :
    ∀ᶠ b in generic a, ∃ F : Finset (Vec d → ℂ),
      (∀ f ∈ F, AnalyticAt ℂ f b) ∧
      ∀ᶠ y in 𝓝 b, ∀ z, monic (c y) (z-w) = 0 → ∃ f ∈ F, f y = z := by
  classical
  let p := fun y => monicPoly (c y)
  let q := fun (_ : Unit) (_ : Vec d) => (0 : Polynomial ℂ)
  let L := fun y => rootSet (fun _ => True) (p y) (fun i => q i y)
  have hb := generic_branches (p := p) (q := q) (n := 0)
    (Eventually.of_forall fun y => monicPoly_degree (c y)) (by simp [q])
    (analytic_monicPoly_coeff hc) (fun _ _ => analyticAt_const) (fun _ => True)
  filter_upwards [hb] with b hb
  obtain ⟨g,hg,he⟩ := hb
  let f := fun (i : ↥(L b)) y => w + g i y
  refine ⟨Finset.univ.image f,?_,?_⟩
  · intro h hh
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hh
    exact analyticAt_const.add (hg i).1
  filter_upwards [he] with y hy z hz
  have hm : z-w ∈ L y := (mem_rootSet (monicPoly_degree (c y)).1.ne_zero).mpr
    ⟨by simpa only [eval_monicPoly] using hz, trivial⟩
  have hL : L y = Finset.univ.image (fun i => g i y) := hy.2
  rw [hL] at hm
  obtain ⟨i,hi,hz'⟩ := Finset.mem_image.mp hm
  exact ⟨f i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,by simp [f,hz']⟩

theorem Family.exists_branches (h : Family S D) :
    ∃ (a : Vec d) (F : Finset (Vec d → ℂ)), (∀ f ∈ F, AnalyticAt ℂ f a) ∧
      ∀ᶠ y in 𝓝 a, ∀ z, (y,z) ∈ S → ∃ f ∈ F, f y = z := by
  classical
  obtain ⟨a,ε,hε,ha⟩ := h.exists_away
  let I := ↥{z : ℂ | (a,z) ∈ S}
  letI : Fintype I := (h.finite a).fintype
  choose m c hm hc hc₀ he using fun i : I =>
    (h.equation _ (h.avoids _ i.property)).prepared i.property (h.finite a)
  obtain ⟨C,hC,hb⟩ := h.bound
  let K := Metric.closedBall (0 : ℂ) (C*(2+‖a‖))
  have hK : ∀ᶠ y in 𝓝 a, ∀ z, (y,z) ∈ S → z ∈ K := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const
      (lt_add_one ‖a‖)] with y hy z hz
    apply mem_closedBall_zero_iff.mpr
    exact (hb _ hz).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  have hpol : ∀ᶠ y in 𝓝 a, ∀ z ∈ K, (y,z) ∈ S → ∃ i : I, monic (c i y) (z-i.val) = 0 := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z _
    by_cases hz : (a,z) ∈ S
    · let i : I := ⟨z,hz⟩
      exact (he i).mono fun _ he hu => ⟨i,he.mp hu⟩
    by_cases hd : D (a,z) = 0
    · have hlt : ‖D (a,z)‖ < ε := by simpa [hd] using hε
      filter_upwards [(continuous_fst.tendsto (a,z)).eventually ha,
        (h.analytic _).continuousAt.norm.eventually_lt continuousAt_const hlt] with u hu hv hm'
      exact (hv.not_ge (hu _ hm')).elim
    have hn : (a,z) ∉ closure S := fun hc => hz (h.mem_of_closure hc hd)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with u hu hv
    exact (hu (subset_closure hv)).elim
  have hg := eventually_all.mpr fun i : I => generic_cover (hc i) i.val
  obtain ⟨b,hg',he'⟩ := (hg.and
    ((eventually_eventually_nhds.mpr (hK.and hpol)).filter_mono generic_le_nhds)).exists
  choose F hF hcov using hg'
  refine ⟨b,Finset.univ.biUnion F,?_,?_⟩
  · intro f hf
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hf
    exact hF i f hi
  filter_upwards [he',eventually_all.mpr hcov] with y hy hh z hz
  obtain ⟨i,hi⟩ := hy.2 z (hy.1 z hz) hz
  obtain ⟨f,hf,hfz⟩ := hh i z hi
  exact ⟨f,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hf⟩,hfz⟩

end ZilberPink.Coordinates.Radial
