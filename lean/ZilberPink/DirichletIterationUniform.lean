import ZilberPink.DirichletIterationLocal
import ZilberPink.DirichletIterationBounds
import ZilberPink.DirichletIntegral
import ZilberPink.DirichletCollarLipschitz

/-!
# Uniform comparison at every stage of the iteration
-/

/-!
## Bounding three derivatives of an integrated scalar field
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {K : Set ℂ} {u : ℂ} {f : Point → ℝ}

theorem parts_total (hk : IsCompact K) (l : List ℂ) (h : Along K f u) :
    parts l (total K f) u = total K (parts (l.map fun v => (v,0)) f) u := by
  induction l generalizing f with
  | nil => rfl
  | cons v l ih =>
    have he : D v (total K f) =ᶠ[𝓝 u] total K (D (v,0) f) := by
      filter_upwards [h.near hk] with s hs
      rw [D,(hs.fromIntegral hk).fderiv,total,ContinuousLinearMap.integral_apply (hs.derivative.integrable hk)]
      rfl
    exact (parts_congr l he).eq_of_nhds.trans (ih fun z hz => (h z hz).D _)

theorem integrated_third (hk : IsCompact K) {s C : ℝ} (h : Along K f s)
    (hb : ∀ z ∈ K, ‖parts [(1,0),(1,0),(1,0)] f (s,z)‖ ≤ C)
    {a : ℝ → ℝ} (he : a =ᶠ[𝓝 s] total K f ∘ Complex.ofRealCLM) :
    DifferentiableAt ℝ a s ∧ DifferentiableAt ℝ (deriv a) s ∧
      DifferentiableAt ℝ (deriv (deriv a)) s ∧ |deriv (deriv (deriv a)) s| ≤ C * volume.real K := by
  have hh := h.smooth_total hk
  have ha : Smooth a s := by
    filter_upwards [eventually_eventually_nhds.mpr he,(Complex.continuous_ofReal.tendsto s).eventually hh] with x hx hy
    exact (hy.comp x Complex.ofRealCLM.contDiff.contDiffAt).congr_of_eventuallyEq hx
  have hd (b : ℝ → ℝ) : deriv b = D 1 b := rfl
  simp only [hd]
  refine ⟨ha.diff,(ha.D 1).diff,((ha.D 1).D 1).diff,?_⟩
  have ht := ((parts_congr [1,1,1] he).eq_of_nhds.trans (parts_linear [1,1,1] Complex.ofRealCLM hh)).trans
    (parts_total hk _ h)
  change ‖parts [1,1,1] a s‖ ≤ _
  rw [ht]
  exact norm_setIntegral_le_of_norm_le_const hk.measure_lt_top hb

end
end ZilberPink.Energy.Dirichlet.Weighted

/-! ## The uniform error bound -/

namespace ZilberPink.Energy.Dirichlet.Weighted.Packet

open Function Matrix Filter Set MeasureTheory Hermitian Cut Metric
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {α F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {K U V : Set ℂ}
    (P : Packet X ρ K) (B : Deformation U) {c : ℂ}

private theorem smooth_of_shift {p : Point} {f : Point → ℝ} (h : Smooth (fun y => f (y+p)) 0) : Smooth f p := by
  have ht : Tendsto (fun y : Point => y-p) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous (fun y : Point => y-p) by fun_prop).tendsto p
  filter_upwards [ht.eventually h] with y hy
  have hs := hy.comp y (show ContDiffAt ℝ ∞ (fun z : Point => z-p) y from contDiffAt_id.sub contDiffAt_const)
  simpa only [Function.comp_def,sub_add_cancel] using hs

theorem kernel_bounds [Nonempty Ω] (hp : P.Repeats) (hB : Controlled B V)
    (ho : IsOpen U) (hV : V ⊆ U) (hk : IsCompact K) (hK : K ⊆ X.base)
    (δ : α → {s // Small c s}) (n : α → ℕ) (t : α → ℂ) (s : α → ℝ)
    (hb : ∀ i, InBand V c (t i) (s i)) (l : List Point) :
    let f := fun i => (P.iterate (δ i).property (n i)).kernel B c (t i)
    ∃ C, ∀ z ∈ K, ∀ i, Smooth (f i) (s i,z) ∧ ‖parts l (f i) (s i,z)‖ ≤ C := by
  let Q := fun i => P.iterate (δ i).property (n i)
  let f := fun i => (Q i).kernel B c (t i)
  have hband (i : α) : InBand U c (t i) (s i) :=
    ⟨(hb i).1,(hb i).2.1,hV (hb i).2.2.1,fun j => hV ((hb i).2.2.2 j)⟩
  obtain ⟨S,hS⟩ := exists_center_sheets X
  have hh (z : ℂ) (hz : z ∈ K) : ∃ C, ∀ᶠ y in 𝓝 z, y ∈ K → ∀ i,
      Smooth (f i) (s i,y) ∧ ‖parts l (f i) (s i,y)‖ ≤ C := by
    obtain ⟨a,ha,hu⟩ := nhds_basis_closedBall.mem_iff.mp ((S z).open_region.mem_nhds (hS z (hK hz)))
    let Y := K ∩ closedBall z a
    let v : α × Y → Point := fun j => (s j.1,j.2)
    have he := P.local_bounds B (S z) hp hB (hk.inter_right isClosed_closedBall)
      inter_subset_left (inter_subset_right.trans hu) (fun j : α × Y => δ j.1) (fun j => n j.1)
      (fun j => t j.1) v (fun j => hb j.1) (fun j => j.2.property)
    obtain ⟨C,hC⟩ := he.bound l
    refine ⟨C,?_⟩
    filter_upwards [closedBall_mem_nhds z ha] with y hy hy' i
    let j : α × Y := (i,⟨y,hy',hy⟩)
    let g := (Q i).localKernel B c (t i) (S z)
    have hg : Smooth g (s i,y) := smooth_of_shift (he.smooth j)
    have ht : f i =ᶠ[𝓝 ((s i:ℂ),y)] g := (Q i).kernel_eq B c (t i) ho (hband i) hy' (hu hy)
    refine ⟨((eventually_eventually_nhds.mpr ht).and hg).mono fun _ hh => hh.2.congr_of_eventuallyEq hh.1,?_⟩
    rw [(parts_congr l ht).eq_of_nhds]
    have hl : ‖parts l (fun p => g (p+((s i:ℂ),y))) 0‖ ≤ C := hC j
    simpa only [parts_translate,zero_add] using hl
  obtain ⟨C,hC⟩ := Collar.bounded_of_local (g := fun i y => ‖parts l (f i) (s i,y)‖) hk (by
    intro z hz
    obtain ⟨C,hC⟩ := hh z hz
    exact ⟨C,hC.mono fun _ hy hy' i => (hy hy' i).2⟩)
  exact ⟨C,fun z hz i => ⟨((hh z hz).choose_spec.self_of_nhds hz i).1,hC z hz i⟩⟩

theorem uniform_error [Nonempty Ω] (hp : P.Repeats) (hB : Controlled B V)
    (ho : IsOpen U) (hV : V ⊆ U) (hk : IsCompact K) (hK : K ⊆ X.base)
    (hn : volume (frontier K) = 0) (c : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 ≤ s → ∀ (h : Small c s) j t, (∀ u ∈ Icc 0 s, InBand V c t u) →
      (P.iterate h (j+1)).price B t ≤ step c ((P.iterate h j).price B) (s,t) + C*s^3 := by
  let I := {s // Small c s} × ℕ × {p : ℂ × ℝ // InBand V c p.1 p.2}
  obtain ⟨A,hA⟩ := P.kernel_bounds B hp hB ho hV hk hK (fun i : I => i.1) (fun i => i.2.1)
    (fun i => i.2.2.val.1) (fun i => i.2.2.val.2) (fun i => i.2.2.property) [(1,0),(1,0),(1,0)]
  let C := |A| * volume.real K
  have hC : 0 ≤ C := mul_nonneg (abs_nonneg _) measureReal_nonneg
  refine ⟨C,hC,fun s hs h j t ht => ?_⟩
  let L := P.iterate h j
  have htU : t ∈ U := hV (ht s (right_mem_Icc.mpr hs)).2.2.1
  refine L.comparison B c t ho htU hk hK hn hs hC h fun u hu => ?_
  let i : I := (⟨s,h⟩,j,⟨(t,u),ht u hu⟩)
  have ha : Along K (L.kernel B c t) u := fun z hz => (hA z hz i).1
  have he : L.margin B c t =ᶠ[𝓝 u] total K (L.kernel B c t) ∘ Complex.ofRealCLM :=
    (inBand_near ho ⟨(ht u hu).1,(ht u hu).2.1,htU,fun k => hV ((ht u hu).2.2.2 k)⟩).mono
      fun _ hy => L.margin_total B c t hk hK hy.2.1
  exact integrated_third hk ha (fun z hz => ((hA z hz i).2).trans (le_abs_self _)) he

end
end ZilberPink.Energy.Dirichlet.Weighted.Packet
