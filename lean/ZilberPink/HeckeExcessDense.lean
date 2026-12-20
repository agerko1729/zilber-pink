import ZilberPink.HeckeExcessMotion
import ZilberPink.AndreParametersDense
import ZilberPink.HeckeSurfaceTriples

/-!
# One prescribed rational period orbit on a varying special input
-/

namespace ZilberPink.Legendre.HeckeExcess

open Filter Function Set Coordinates ModelObj DisjointCusp PlaneGraph AffineLine TriangleCusp Factors
open scoped Topology
noncomputable section

private def shift (q : ℚ) : RationalChange 2 where
  l := !![1,q;0,1]
  v := !![1,-q;0,1]
  lv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  vl := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  l_rat := fun i j => ⟨!![1,q;0,1] i j,by fin_cases i <;> fin_cases j <;> simp⟩
  v_rat := fun i j => ⟨!![1,-q;0,1] i j,by fin_cases i <;> fin_cases j <;> simp⟩

theorem infinite_matches {x : ℂ} (hx : x ∉ twice) : {y : Space twice | PeriodMatch x (coord y)}.Infinite := by
  let i := Patch.pick x
  let g := fun y : Space twice => i.value (coord y)
  let S := {y : Space twice | PeriodMatch x (coord y)}
  intro hs
  have hi := mem_pick hx
  have h : ∀ᶠ z in 𝓝 (i.value x), ∀ q : ℚ, z = i.value x + q → z ∈ g '' S := by
    rw [← (i.analytic_value hi).hasStrictDerivAt.map_nhds_eq (i.deriv_value_ne hi),eventually_map]
    filter_upwards [i.isOpen.mem_nhds hi,twice.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with y hy hy' q he
    obtain ⟨e,he'⟩ := rational_marking (mem_pick hy') hy
    have hm : Matches (shift q).l (i.value x) (i.value y) := by simp [Matches,shift,he]
    exact ⟨AffineLine.of y hy',⟨e.comp (shift q),he'.self_of_nhds.compose hm⟩,rfl⟩
  let f := fun t : ℝ => i.value x + (t:ℂ)
  have hf : Injective f := fun _ _ he => Complex.ofReal_injective (add_left_cancel he)
  have ht : Tendsto f (𝓝 0) (𝓝 (i.value x)) := by
    simpa [f] using (show ContinuousAt f 0 by unfold f; fun_prop).tendsto
  have he : (f ⁻¹' (g '' S)).Finite := (hs.image g).preimage hf.injOn
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp (ht.eventually h)
  obtain ⟨a,ha,ha'⟩ := (he.countable.dense_compl ℝ).exists_mem_open ho ⟨_,h₀⟩
  obtain ⟨q,hu,hv⟩ := (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).exists_mem_open
    (ho.sdiff he.isClosed) ⟨a,ha',ha⟩
  exact hv (hU hu q (by simp [f]))

theorem dense_matches {x : ℂ} (hx : x ∉ twice) : Dense {y : Space twice | PeriodMatch x (coord y)} := by
  intro z
  by_contra hn
  exact infinite_matches hx (((model twice).finite_proper_curve (sdim_whole twice).le isClosed_closure
    (subset_univ _) (fun he => hn (he (mem_univ z)))).subset subset_closure)

variable {k : ℕ}

def parameters (x : (power k).X) := Factors.values (origin.slot line k) x

theorem parameters_injective : Injective (parameters (k:=k)) :=
  fun _ _ h => origin.power_ext line (Subsingleton.elim ..) (fun i => coord_injective (congrFun h i))

def Varying (Y : Subvariety (power k).X) : Prop :=
  ∀ i c, ¬ (Y : Set (power k).X) ⊆ {z | parameters z i = c}

theorem subset_of_matches {x : ℂ} (hx : x ∉ twice) {Y : Subvariety (power k).X} (hy : Varying Y)
    (hd : (joint k).V.data.e Y = 0) {D : Set (power k).X} (hD : IsClosed D)
    (hs : ∀ z ∈ (Y : Set (power k).X), (∀ i, PeriodMatch x (parameters z i)) → z ∈ D) :
    (Y : Set (power k).X) ⊆ D := by
  obtain ⟨z,hz,h,he⟩ := (ordinary_decomposition k).domain_pattern (origin.slot_regular line k) Y
  let l := (Factors.parameterClasses (parameters z)).ncard
  obtain ⟨v,hv⟩ : ∃ v : Fin l → Fin k, ∀ i, parameters z i ∉ exceptional → ∃ j, PeriodMatch (parameters z (v j)) (parameters z i) := Factors.exists_representatives (parameters z)
  let F := projection_regular v
  have ht : sdim Y = l := by
    rw [Variation.source_defect_sdim,he] at hd
    exact (sub_eq_zero.mp hd).symm
  have hA : F.imageClosure Y = whole (power l).X := by
    have hi : Injective (fun z : (power k).X => (Classical.arbitrary origin.X,parameters z)) :=
      fun _ _ h => parameters_injective (congrArg Prod.snd h)
    have hs := (power k).image_dimension_of_finite_fiber (power l) F hz (h.finite_fiber hi hv (projection v z))
    by_contra hn
    have hh := sdim_strictMono (power l).smooth.1 (lt_of_le_of_ne (le_whole _) hn)
    have he : sdim (whole (power l).X) = l := by
      rw [origin.dim_power,origin_dimension,show sdim (whole line.X) = 1 from sdim_whole twice,mul_one,zero_add]
    rw [he,←ht] at hh
    omega
  let H := {y : (power l).X | ∀ i, PeriodMatch x (parameters y i)}
  have hu : Dense H := origin.dense_slots line (dense_matches hx) l
  refine F.subset_closed_of_dense_image Y (H:=H) (by rw [hA]; exact subset_univ _) (fun y _ => hu y) hD ?_
  rintro y ⟨hy',hm⟩
  apply hs y hy'
  intro i
  have hn : parameters z i ∉ exceptional := fun he => hy i _ (h.fixed i he)
  obtain ⟨j,hj⟩ := hv i hn
  have hh : PeriodMatch x (parameters y (v j)) := by
    have hh : PeriodMatch x (parameters (projection v y) j) := hm j
    simpa only [parameters,projection_values,comp_apply] using hh
  obtain ⟨a,ha⟩ := hh
  obtain ⟨b,hb⟩ := h.related hy' hj
  exact ⟨b.comp a,hb.compose ha⟩

end
end ZilberPink.Legendre.HeckeExcess
