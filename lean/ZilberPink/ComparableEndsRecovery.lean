import ZilberPink.ComparableEndsTests
import ZilberPink.ComparableEndsExtract

/-! # Opposition rules out escape in the next weight quotient -/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open JointCusp Filter Matrix Set
open scoped Topology

variable {α : Type} {l : Ultrafilter α} {r : ℕ} {M B : Mat r} (D : Chains M)
    {a : Fin r → ℤ} {p q j w : ℤ} {f u v : α → Vec r} {b : Vec r}

theorem Tests.recover (hf : D.Tests (l:Filter α) a B p f) (h : D.LimitFiltration w a B)
    (hj : j < 0) (hq : q ≤ p) (ho : w+j < p+q) (hb : Tendsto v (l:Filter α) (𝓝 b))
    (hu : ∀ᶠ x in (l:Filter α), u x ∈ D.level j ∧
      u x - star (u x) ∈ stepSpace a B q ⊔ D.level (j-1) ∧ f x - v x - u x ∈ D.level (j-1)) :
    ∃ c, Tendsto (fun x => D.keep (j-1) (u x)) (l:Filter α) (𝓝 c) := by
  obtain ⟨Q,C,hB,hl⟩ := h.split
  let K := D.keep (j-1)
  let T := stepSpace a B q ⊔ D.level (j-1)
  apply limit_of_rescaled
  intro s hs c hc
  have he : Tendsto (fun x => s x • K (f x)) (l:Filter α) (𝓝 c) := by
    have ht := (hs.smul ((K.continuous.tendsto _).comp hb)).add hc
    rw [zero_smul,zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [hu] with x hx
    have he := D.keep_zero.mpr hx.2.2
    rw [map_sub,map_sub,sub_eq_zero,sub_eq_iff_eq_add] at he
    change s x • K (v x) + s x • K (u x) = s x • K (f x)
    unfold K
    rw [he,smul_add,add_comm]
  have ha := hf (j-1) (by omega) _ _ hs _ he
  have hw : c ∈ D.level j := by
    apply (D.level j).closed_of_finiteDimensional.mem_of_tendsto hc
    filter_upwards [hu] with x hx
    exact ((D.level j).restrictScalars ℝ).smul_mem _ ((D.keep_mem_iff (D.level_mono (by omega))).mpr hx.1)
  have ht : c - star c ∈ T := by
    apply T.closed_of_finiteDimensional.mem_of_tendsto (hc.sub hc.star)
    filter_upwards [hu] with x hx
    rw [star_smul,star_trivial,← smul_sub,← D.keep_star hB.n.1,← map_sub]
    exact (T.restrictScalars ℝ).smul_mem _ ((D.keep_mem_iff le_sup_right).mpr hx.2.1)
  have hle : stepSpace a B p ≤ stepSpace a B q := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,fun i hi => hv i (fun hh => hi (hq.trans hh)),rfl⟩
  have hc' : star c ∈ T := by
    simpa only [sub_sub_cancel] using T.sub_mem (sup_le_sup hle le_rfl ha) ht
  have hprev := hB.prev D hl hw ha hc' ho
  have hh : K c = c := by
    apply tendsto_nhds_unique ((K.continuous.tendsto _).comp hc)
    refine hc.congr' (Eventually.of_forall fun x => ?_)
    change s x • K (u x) = K (s x • K (u x))
    rw [show K (s x • K (u x)) = s x • K (K (u x)) from (K.restrictScalars ℝ).map_smul _ _]
    exact congrArg (s x • ·) (D.keep_keep _ _).symm
  exact hh.symm.trans (D.keep_zero.mpr hprev)

end ZilberPink.Coordinates.WeightEstimate.Chains
