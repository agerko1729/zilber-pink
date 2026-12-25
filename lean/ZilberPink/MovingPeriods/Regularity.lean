import ZilberPink.BKUImages
import ZilberPink.BKUJointRestriction
import ZilberPink.BranchProper
import ZilberPink.MovingPeriods.Charts
import ZilberPink.RestrictedLevelArithmetic
import ZilberPink.RestrictedLevelFree
import ZilberPink.TorsionFreeDomain

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

private theorem enlarge_graph {k d p : ℕ} {q : Vec k → Vec d} {ψ : Vec d → Vec k}
    {x : Vec k} (hd : d ≤ p) (hq : AnalyticAt ℂ q x) (hψ : AnalyticAt ℂ ψ (q x)) :
    ∃ (v : Vec k → Vec p) (f : Vec p → Vec k), AnalyticAt ℂ v x ∧
      AnalyticAt ℂ f (v x) ∧ ∀ y, f (v y) = ψ (q y) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hd
  let v := fun t => Fin.append (q t) (0 : Vec e)
  let l := HodgeSum.left (r := d) (s := e)
  have hv : AnalyticAt ℂ v x := by
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.addCases
    · simpa only [v,Fin.append_left] using analyticAt_pi_iff.mp hq _
    · simp only [Fin.append_right]; exact analyticAt_const
  have hl (y) : l (v y) = q y := HodgeSum.left_append _ _
  have ha : AnalyticAt ℂ l (v x) :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (Fin.castAdd e i)
  exact ⟨v,ψ ∘ l,hv,hψ.comp_of_eq ha (hl x),fun y => congrArg ψ (hl y)⟩

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {z : B.X}
  {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ)

theorem moving_rank_whole (z : B.X) :
    V.restrictedMonodromyRank (whole B.X) = V.monodromyOrbitRank z := by
  have hi : B.M.regular_id.imageClosure (whole B.X) = whole B.X := by
    apply SetLike.coe_injective
    change closure (id '' univ) = univ
    simp
  exact V.restrictedMonodromyRank_eq B.M.regular_id hi z

theorem hodgeSingular_empty_of_moving_graph (hl : V.DomainLevel B.smooth z Γ)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hG : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))
    (hN : ∀ e ∈ Γ, e.l ∈ normalizer (lieSpace (V.rational_algebraicMonodromy z)))
    (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (hpr : CompactLifts (V.hodgePeriodMap hg B.smooth))
    (hfull : V.data.p (whole B.X) = V.restrictedMonodromyRank (whole B.X)) :
    V.hodgeSingular hg = ∅ := by
  letI := V.t2Space_domain B.smooth hg hl
  letI := V.locallyCompactSpace_domain B.smooth hg hl
  letI := B.M.pathConnected_points
  let hD := V.hodgeDomain_locallySaturated hQ hG B.smooth
  let S := V.domainBranch B.smooth hg hQ hI hD (V.period_mem_hodgeDomain hg B.smooth) rfl
  let A := V.domainPeriodImage hg (V.hodgeDomain z) (whole B.X)
  have hA : A = range S.map := V.domainPeriodImage_whole_eq_range B.smooth hg
  have hc : IsClosed A := V.isClosed_domainPeriodImage_of_compactLifts B.smooth hg hl hpr
  have hm : V.data.p (whole B.X) = V.monodromyOrbitRank z :=
    hfull.trans (V.moving_rank_whole (B := B) z)
  unfold hodgeSingular domainSingular
  rw [show closure (V.domainPeriodImage hg (V.hodgeDomain z) (whole B.X)) = range S.map from hc.closure_eq.trans hA]
  apply eq_empty_of_forall_notMem
  rintro _ ⟨u,⟨⟨t,rfl⟩,hu⟩,_⟩
  let x := B.M.value t
  change ¬ ∃ k, Regular (range S.map) (S.val x) k at hu
  obtain ⟨k,⟨L⟩⟩ := S.charts (S.val x)
  obtain ⟨X⟩ := B.smooth.2.exists_local_plot x
  have hx : S.val x ∈ A := hA.symm ▸ mem_range_self _
  obtain ⟨R⟩ := V.embedded_periodImage_of_compactLifts B.smooth hg hl hpr L hx
  have hz : ComplexGerms.ZerosAt (L.coord '' (range S.map ∩ L.region)) (S.coord L x) := by
    rw [←hA]
    exact R.zerosAt ⟨_,⟨hx,L.mem⟩,rfl⟩
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  let C : V.hodgeDomain z := ⟨_,V.transportedFrame_mem_hodgeDomain B.smooth γ⟩
  have hC : Polarized V.weight V.label (V.Q z) C.val.val := V.polarized_transportedFrame γ
  have hCx : project C = S.val x := rfl
  obtain ⟨hc',hr⟩ := V.moving_transported (B := B) γ
  obtain ⟨d,K,P,hd,hK,hK₀,hP,hP₀,h⟩ := V.moving_leaf_parameters (B := B) z hC hc'
  have hd' : d ≤ (V.data.p (whole B.X)).toNat := by
    rw [hr,←hm] at hd
    omega
  obtain ⟨q,ψ,hq,hψ,he⟩ := separated_parameters hQ hD C hCx
    (PolarizedQuotient.locallySeparated_of_torsionFree hQ hI hfree univ C.val) L hK hK₀ hP hP₀
  obtain ⟨v,f,hv,hf,he'⟩ := enlarge_graph hd' hq hψ
  have hnear (y : B.X) (hy : S.val x = S.val y) :
      B.M.Near y fun w => S.coord L w = f (v (S.coord L w)) := by
    obtain ⟨Y⟩ := B.smooth.2.exists_local_plot y
    have hy' : V.polarizedPeriodMap hg (B.M.point (Y.g 0)) = PolarizedQuotient.mk Γ C.val := by
      rw [Y.center]
      exact congrArg Subtype.val (hCx.trans hy).symm
    obtain ⟨U,hU,hU'⟩ := V.moving_plot_lift (B := B) hg hQ hN C.val hC Y.plot hy'
    apply Y.near_of_eventually
    filter_upwards [hU',hU.eventually h,hU.eventually he] with t ht ht' heq
    obtain ⟨ht,D,hD',hDC,hDs⟩ := ht
    obtain ⟨_,_,hdet,hlow⟩ := PolarizedQuotient.lowerFrame_spec ht
    rw [he']
    exact heq (S.val (Y.g t)) ht (ht' hdet hlow D hD' hDC hDs)
  have hgraph : S.HasGraph x := (S.graph_iff L L.mem).mpr ⟨v,f,hv,hf,hnear x rfl⟩
  have hsupport (y : B.X) (hy : S.val x = S.val y) : S.Supports S x y :=
    (S.supports_iff S X hy L L.mem hv hf (hnear x rfl)).mpr (hnear y hy)
  exact hu ⟨_,S.regular_of_supports S X L Subset.rfl hpr hz hgraph hsupport⟩

private theorem level_of_integralDomain (hi : Γ ≤ V.integralDomainGroup B.smooth z) :
    V.DomainLevel B.smooth z Γ := by
  refine ⟨V.preservesDomain_iff.mpr (hi.trans inf_le_right),?_⟩
  rw [Subgroup.relIndex_eq_one.mpr (hi.trans inf_le_left)]
  exact one_ne_zero

/-- Full moving rank gives a smooth period image at a torsion-free integral domain level. -/
theorem hodgeSingular_empty_of_moving_compactLifts (hi : Γ ≤ V.integralDomainGroup B.smooth z)
    (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1)
    (hpr : CompactLifts (V.hodgePeriodMap hg B.smooth))
    (hfull : V.data.p (whole B.X) = V.restrictedMonodromyRank (whole B.X)) :
    V.hodgeSingular hg = ∅ := by
  let G := V.rational_genericGroup B.smooth z
  apply V.hodgeSingular_empty_of_moving_graph (B := B) hg (V.level_of_integralDomain (B := B) hi)
    (fun e he => V.integralDomainGroup_isometry B.smooth z e (hi he)) (fun _ he => (hi he).1.1)
    _ _ hfree hpr hfull
  · intro e he T hT
    have he' := (hi he).1.2
    change e.l * T * e.v ∈ _
    rw [←Matrix.inv_eq_right_inv e.lv]
    exact G.mul_mem _ (G.mul_mem _ he' _ hT) _ (G.inv_mem he')
  · exact fun e he => (V.rational_algebraicMonodromy z).groupNormalizer_le
      (V.normalMonodromy_smooth B.smooth z (hi he).1.2)

/-- Fixed factors are allowed. No finite-index hypothesis on the level is needed. -/
theorem hodgeSingular_empty_of_moving_full (hi : Γ ≤ V.integralIdentityGroup B.smooth z)
    (hn : NeatLevel Γ) (hproper : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (hfull : V.data.p (whole B.X) = V.restrictedMonodromyRank (whole B.X)) :
    V.hodgeSingular hg = ∅ := by
  have hi' := hi.trans (V.integralIdentityGroup_le_domain B.smooth z)
  letI := V.locallyCompactSpace_domain B.smooth hg (V.level_of_integralDomain (B := B) hi')
  exact V.hodgeSingular_empty_of_moving_compactLifts (B := B) hg hi' (fun _ he hf => hn.eq_one he hf)
    (CompactLifts.of_proper hproper) hfull

theorem domainConclusion_moving_full (hi : Γ ≤ V.integralIdentityGroup B.smooth z)
    (hn : NeatLevel Γ) (hproper : IsProperMap (V.hodgePeriodMap hg B.smooth))
    (hfull : V.data.p (whole B.X) = V.restrictedMonodromyRank (whole B.X)) :
    V.chosenImageNumerical hg = ∅ ∧ V.chosenCombined hg (V.hodgeSingular hg) = ∅ ∧
      V.ChosenConclusion hg (V.hodgeSingular hg) := by
  rw [V.hodgeSingular_empty_of_moving_full (B := B) hg hi hn hproper hfull]
  apply V.chosen_empty_of_tests hg B.smooth rfl
  rw [V.imageNumerical_eq_smooth B.smooth]
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  exact D.numerical_empty_of_full_moving ((hfull.trans (V.moving_rank_whole (B := B) z)).trans (D.orbitRank_at z)).ge

end
end ZilberPink.Coordinates.Variation

/-!
## The full singularity test at connected neat level

Full moving period dimension gives the empty family for every variation.
-/

namespace ZilberPink.Coordinates.BKU
open Set DomainQuotient
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hi : Γ ≤ V.integralIdentityGroup B.smooth z)
    (hn : NeatLevel Γ) (hp : IsProperMap (V.hodgePeriodMap hg B.smooth))
local notation "E" => whole B.X

theorem integral_level (ht : Γ ≤ V.integralIdentityGroup B.smooth z) : V.DomainLevel B.smooth z Γ := by
  have hd := ht.trans (V.integralIdentityGroup_le_domain B.smooth z)
  refine ⟨V.preservesDomain_iff.mpr (hd.trans inf_le_right),?_⟩
  rw [Subgroup.relIndex_eq_one.mpr (hd.trans inf_le_left)]
  exact one_ne_zero

include hi hn hp in
/-- Properness is used at the actual chosen level. There is no
generic or pointwise assumption on the stationary factor. -/
theorem atypical_empty_of_full_moving (he : V.data.p E = V.restrictedMonodromyRank E) : atypical V hg = ∅ := by
  have hl := integral_level (B:=B) V hi
  rw [atypical_eq V hg B.smooth hl hp,V.atypicalBySheaf_eq,V.atypicalByDimension_eq B.smooth hg hl]
  exact (V.domainConclusion_moving_full (B:=B) hg hi hn hp he).2.1

end
end ZilberPink.Coordinates.BKU
