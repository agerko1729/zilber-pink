import ZilberPink.FirstMonodromyJet

/-! A family need only be holomorphic near the fixed compact path.
In particular punctures outside that path can move with the parameter. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open DiskFlow Coordinates Filter Set Matrix
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
variable {r : ℕ} {D : Set ℂ} {x y : D} {γ : Path x y} {A : Z × ℂ → Mat r} {a : Z}

/-- Local solutions followed along the same path for nearby parameters. -/
def Branches (A : Z × ℂ → Mat r) (a : Z) (γ : Path x y) (W : I → Z → Mat r) : Prop :=
  ∀ᶠ w in 𝓝 a, Along (LinearAt (fun t => A (w,t))) γ (fun s => W s w)

theorem exists_branches (ha : ∀ s : I, AnalyticAt ℂ A (a,(γ s).val)) (L : Z → Mat r) :
    ∃ W, Branches A a γ W ∧ W 0 = L := by
  classical
  let g := fun t => (γ t).val
  have hc : Continuous g := continuous_subtype_val.comp γ.continuous
  let R := Set.range g
  let δ : Path (⟨g 0,mem_range_self 0⟩ : R) (⟨g 1,mem_range_self 1⟩ : R) :=
    ⟨⟨fun t => ⟨g t,mem_range_self t⟩,hc.subtype_mk _⟩,rfl,rfl⟩
  have he : ∀ᶠ w in 𝓝 a, ∀ z ∈ R, AnalyticAt ℂ A (w,z) := by
    apply (isCompact_range hc).eventually_forall_of_forall_eventually
    rintro _ ⟨s,rfl⟩
    exact (ha s).eventually_analyticAt
  have h (w : Z) : ∃ u : I → Mat r, u 0 = L w ∧
      ((∀ z ∈ R, AnalyticAt ℂ A (w,z)) → Along (LinearAt (fun t => A (w,t))) γ u) := by
    by_cases ht : ∀ z ∈ R, AnalyticAt ℂ A (w,z)
    · have hj : AnalyticOnNhd ℂ (fun t => A (w,t)) R := fun z hz =>
        (ht z hz).comp (analyticAt_const.prod analyticAt_id)
      obtain ⟨u,hu,hu₀,_⟩ := (linearTable hj).transport.continuation δ (L w)
      exact ⟨u,hu₀,fun _ => hu⟩
    exact ⟨fun _ => L w,rfl,fun hk => (ht hk).elim⟩
  choose V h₀ hV using h
  exact ⟨fun s w => V w s,he.mono hV,funext h₀⟩

theorem Along.constant_in_frame {M U : ℂ → Mat r} {f : I → Mat r} (hf : Along (LinearAt M) γ f)
    {J : Set I} (hc : IsPreconnected J)
    (hu : ∀ s ∈ J, ∀ᶠ z in 𝓝 (γ s).val, Fundamental M U z) {s t : I} (hs : s ∈ J) (ht : t ∈ J) :
    (U (γ s).val)⁻¹ * f s = (U (γ t).val)⁻¹ * f t := by
  letI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hc
  let F := fun v : J => (U (γ v.val).val)⁻¹ * f v.val
  have he : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).mpr fun b => by
    obtain ⟨W,hW,hw⟩ := hf b.val
    have hU := hu b.val b.property
    have h₀ : ∀ᶠ z in 𝓝 (γ b.val).val, Fundamental (fun _ => 0) (fun _ => (1:Mat r)) z :=
      Eventually.of_forall fun z => ⟨by simp,by simpa using hasDerivAt_const z (1:Mat r)⟩
    have hj := connected_germ h₀ hU (F:=W) (by simpa only [Between,LinearAt,mul_zero,sub_zero] using hW)
    have hh : Continuous (fun v : J => (γ v.val).val) :=
      continuous_subtype_val.comp (γ.continuous.comp continuous_subtype_val)
    filter_upwards [hh.continuousAt.eventually (hU.and hj),continuous_subtype_val.continuousAt.eventually hw]
      with v hv hv'
    unfold F
    rw [hv',hw.self_of_nhds,hv.2]
    simp only [connect,inv_one,mul_one,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hv.1.1)]
  exact he.apply_eq_of_preconnectedSpace ⟨s,hs⟩ ⟨t,ht⟩

end
end ZilberPink.Fuchsian.Infinitesimal
