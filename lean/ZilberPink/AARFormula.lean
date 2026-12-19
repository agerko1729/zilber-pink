import ZilberPink.AARExtend

/-!
# Recovering the relative flag on the implicit germ

After clearing denominators the additional coordinates satisfy
fixed algebraic relations. They persist on the whole germ of
the maximal low system.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates Separation MvPolynomial
open scoped Topology

variable {n m : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec m} (N : MaximalSystem I u z)

theorem persists_ratio (hu : Tendsto u (I : Filter ℕ) atTop) (j : Fin n ↪ Fin m)
    (A B : Fin m → JetRing n) (hA : ∀ i e, IsAlgebraic ℚ ((A i).coeff e))
    (hB : ∀ i e, IsAlgebraic ℚ ((B i).coeff e))
    (h : ∀ᶠ a in (I : Filter ℕ), ∀ i, eval (z a ∘ j) (A i) * z a i = eval (z a ∘ j) (B i)) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), (∀ i ∈ N.s, eval w (N.p a i) = 0) →
      ∀ i, eval (w ∘ j) (A i) * w i = eval (w ∘ j) (B i) := by
  let p := fun i => rename j (A i) * X i - rename j (B i)
  have hp (i) : ∀ e, IsAlgebraic ℚ ((p i).coeff e) := by
    obtain ⟨v,hv⟩ := Chow.exists_algebraic_lift (hA i)
    obtain ⟨w,hw⟩ := Chow.exists_algebraic_lift (hB i)
    have h := Chow.algebraic_map (rename j v * X i - rename j w)
    rw [_root_.map_sub,_root_.map_mul,map_rename,map_rename,map_X,hv,hw] at h
    exact h
  have he (i) (t : Vec m) : eval t (p i) = 0 ↔ eval (t ∘ j) (A i) * t i = eval (t ∘ j) (B i) := by
    simp only [p,map_sub,map_mul,eval_X,eval_rename,sub_eq_zero]
  have hh := eventually_all.mpr fun i =>
    N.local_zero hu (fun _ => p i) (lowHeight_const hu (hp i)) (h.mono fun _ h => (he _ _).mpr (h i))
  exact hh.mono fun _ h => (eventually_all.mpr h).mono fun w hw hv i => (he _ _).mp (hw i hv)

end ZilberPink.Precision.Locus.MaximalSystem

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {D} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {Z : ℕ → Subvariety X}
    {A : Matrix (Fin (r*r)) (Fin (n+r*r)) (JetRing (n+r*r))}

namespace ShiftedData

variable (e : D.ShiftedData I u g y Z A)

theorem coord_ratios :
    ∃ C B : Fin (ν+r*r) → JetRing ν,
      (∀ i j, IsAlgebraic ℚ ((C i).coeff j)) ∧ (∀ i j, IsAlgebraic ℚ ((B i).coeff j)) ∧
      (∀ᶠ a in (I : Filter ℕ), ∀ i, eval (e.z a) (C i) ≠ 0 ∧ eval (e.z a) (C i) * e.coords a i = eval (e.z a) (B i)) ∧
      ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (e.z a), RepresentsBase (L := L) w →
        ∀ i, eval w (C i) ≠ 0 ∧ eval w (C i) * D.extendFrame w i = eval w (B i) := by
  obtain ⟨C,B,hC,hB,h⟩ := D.rational_frame
  refine ⟨C,B,hC,hB,?_,e.limit.eventually h.eventually_nhds⟩
  filter_upwards [e.limit.eventually h,e.represents] with a ha he
  exact ha he

theorem chart_formula (N : Locus.MaximalSystem I u e.coords)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hM : M.StableOverAlgebraics)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : M.BaseSamples I u g L.j Z y) (hg : Gap I u g e.coords) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (e.coords a),
      (∀ i ∈ N.s, eval w (N.p a i) = 0) →
        frameValue (flagVariables n r) w = ((e.chart a).θ w)⁻¹ * (e.chart a).S ((e.chart a).π w) := by
  let j : Fin ν ↪ Fin (ν+r*r) := Fin.castAddEmb (r*r)
  let k := flagIndices n r
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have hm (i) : Moderate I u g (fun a => M.chart L.j (y a) i) :=
    Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp ((M.continuousAt_chart hj).tendsto.comp hy) i)
  have hc (i) : Negligible I u g (fun a => M.chart L.j (y a) i - e.coords a (k i)) := by
    apply (e.coords_close hu hy (k i)).congr
    exact .of_forall fun a => congrArg (· - e.coords a (k i)) (congrFun (D.flagGraph_coords (y a)) i)
  have ht := FrameChart.eventually_recovers k e.B hb hu hM hm hg hc N e.chart e.chart_recovers
  obtain ⟨C,B,hC,hB,hz,hr⟩ := e.coord_ratios
  have hp := N.persists_ratio hu.2 j C B hC hB (hz.mono fun a h i => by
    rw [show e.coords a ∘ j = e.z a from e.coords_proj a]
    exact (h i).2)
  filter_upwards [ht,e.origin,hp,hr,N.system.zero] with a ht ho hp hr hz
  have hv : Tendsto (Locus.selectMap j) (𝓝 (e.coords a)) (𝓝 (e.z a)) :=
    e.coords_proj a ▸ (Locus.selectMap j).continuous.tendsto _
  filter_upwards [ht,hp,hv.eventually hr] with w ht hp hr hw
  have hf : Locus.values (N.p a) w - Locus.values (N.p a) (e.coords a) ∈ Locus.free N.s :=
    fun i hi => sub_eq_zero.mpr ((hw i hi).trans (hz i hi).symm)
  let v := w ∘ j
  have hbase : RepresentsBase (L := L) v := by
    unfold RepresentsBase
    rw [← (ho v).1]
    exact (ht hf).2
  have he : w = D.extendFrame v := by
    funext i
    exact mul_left_cancel₀ (hr hbase i).1 ((hp hw i).trans (hr hbase i).2.symm)
  rw [frameValue_flagVariables]
  exact (congrArg (FrameTuple.matrix ν r) he).trans (ho v).2

end ShiftedData

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
