import ZilberPink.OJSpace

/-!
# Jets of holomorphic sections of a moving subspace

The definition uses all holomorphic sections in the subspace
germ. The truncated shifts of a frame give exactly a complex
basis of the resulting submodule.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Set
open scoped Topology

noncomputable section

variable {l r h : ℕ} {B : Frame r h}

def jetSpace (l : ℕ) (B : Frame r h) : Submodule ℂ (Space l r) where
  carrier := {v | ∃ f : ℂ → Fin r → ℂ, AnalyticAt ℂ f 0 ∧
    (∀ᶠ z in 𝓝 0, f z ∈ (B z).mulVecLin.range) ∧ truncate l f = v}
  zero_mem' := by
    refine ⟨fun _ => 0, analyticAt_const, .of_forall fun z => (B z).mulVecLin.range.zero_mem, ?_⟩
    ext p
    simp [truncate, coeff]
  add_mem' := by
    rintro _ _ ⟨f,hf,hm,rfl⟩ ⟨g,hg,hn,rfl⟩
    refine ⟨fun z => f z + g z, hf.add hg, (hm.and hn).mono fun z hz =>
      (B z).mulVecLin.range.add_mem hz.1 hz.2, ?_⟩
    ext p
    simp only [truncate, coeff, Pi.add_apply]
    rw [iteratedDeriv_fun_add (analyticAt_pi_iff.mp hf _).contDiffAt
      (analyticAt_pi_iff.mp hg _).contDiffAt, add_div]
  smul_mem' := by
    rintro c _ ⟨f,hf,hm,rfl⟩
    refine ⟨fun z => c • f z, (show AnalyticAt ℂ (fun _ : ℂ => c) 0 from analyticAt_const).smul hf, hm.mono fun z hz =>
      (B z).mulVecLin.range.smul_mem c hz, ?_⟩
    ext p
    simp only [truncate, coeff, Pi.smul_apply, smul_eq_mul, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Multiplication by a power of the parameter in truncated coordinates. -/
def shift (i : ℕ) (v : Space l r) (p : Index l r) : ℂ :=
  if i ≤ p.1.val then v (⟨p.1.val-i,(Nat.sub_le _ _).trans_lt p.1.isLt⟩,p.2) else 0

theorem shift_mem {v : Space l r} (hv : v ∈ jetSpace l B) (i : ℕ) : shift i v ∈ jetSpace l B := by
  obtain ⟨f,hf,hm,rfl⟩ := hv
  refine ⟨fun z => z^i • f z, (analyticAt_id.pow i).smul hf, hm.mono fun z hz =>
    (B z).mulVecLin.range.smul_mem (z^i) hz, ?_⟩
  ext p
  exact coeff_shift (analyticAt_pi_iff.mp hf p.2) i p.1.val

theorem column_mem (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0) (k : Index l h) :
    column B k ∈ jetSpace l B := by
  refine ⟨shifted B k, analytic_shifted hB k, .of_forall fun z => ?_, rfl⟩
  exact (B z).mulVecLin.range.smul_mem _ ⟨Pi.single k.2 1, Matrix.mulVec_single_one (B z) k.2⟩

private theorem limit_mem_span {I : Type} [Finite I]
    {A : ℂ → I → Space l r} {C : I → Space l r} {v : ℂ → Space l r} {w : Space l r}
    (ha : Tendsto A (𝓝[≠] 0) (𝓝 C)) (hv : Tendsto v (𝓝[≠] 0) (𝓝 w))
    (hi : LinearIndependent ℂ C) (hm : ∀ᶠ z in 𝓝[≠] 0, v z ∈ Submodule.span ℂ (range (A z))) :
    w ∈ Submodule.span ℂ (range C) := by
  by_contra hn
  let D := fun i : Option I => Option.casesOn' i w C
  let E := fun z (i : Option I) => Option.casesOn' i (v z) (A z)
  have hD : LinearIndependent ℂ D := linearIndependent_option'.mpr ⟨hi,hn⟩
  have he : Tendsto E (𝓝[≠] 0) (𝓝 D) := by
    apply tendsto_pi_nhds.mpr
    rintro (_ | i)
    · exact hv
    · exact tendsto_pi_nhds.mp ha i
  obtain ⟨z,hz,hm⟩ := ((he.eventually hD.eventually).and hm).exists
  exact (linearIndependent_option'.mp hz).2 hm

theorem span_columns (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0)
    (hi : LinearIndependent ℂ (B 0).col) :
    Submodule.span ℂ (range (column (l := l) B)) = jetSpace l B := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact column_mem hB k
  rintro _ ⟨f,hf,hm,rfl⟩
  let a : Fin l → ℂ := fun i => i.val
  have ha : Function.Injective a := fun _ _ h => Fin.ext (Nat.cast_injective h)
  have hu : Scale id := by
    unfold Scale
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (div_self hz).symm
  apply limit_mem_span (tendsto_sampledColumn hB ha hu) (tendsto_sampled ha hu hf)
    (independent_columns hB hi)
  have hv : ∀ᶠ s in 𝓝 0, ∀ i, f (a i * s) ∈ (B (a i * s)).mulVecLin.range := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun s : ℂ => a i * s) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using (show Continuous (fun s : ℂ => a i * s) by fun_prop).tendsto 0
    exact ht.eventually hm
  filter_upwards [self_mem_nhdsWithin,hv.filter_mono nhdsWithin_le_nhds] with s hs hv
  rw [span_sampledColumn ha _ hs]
  exact ⟨fun p => f (a p.1 * s) p.2, (mem_evaluateFrame a s B _).mpr hv, rfl⟩

theorem finrank_jetSpace (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) 0)
    (hi : LinearIndependent ℂ (B 0).col) : Module.finrank ℂ (jetSpace l B) = l*h := by
  rw [← span_columns hB hi, finrank_span_eq_card (independent_columns hB hi)]
  simp [Index]

end
end ZilberPink.OrbitDescent.Jet
