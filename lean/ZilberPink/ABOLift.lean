import ZilberPink.ABOChart
import ZilberPink.ProjectivePaths

/-!
# Lifting boundary charts

The logarithmic coordinates are used on the full product
of half-planes. Each covered point then admits a path
marking in a single lifted sector.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.BoundaryChart

open Set Filter HalfplaneProduct PathCover
open scoped Topology Classical
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (D : M.BoundaryChart)

def base (t : Vec D.d × Vec D.k) : X :=
  if h : D.F (t.1,disk t.2) ∈ M.affinePiece D.j (whole X) then h.choose else D.meets.choose

theorem base_spec {p : Vec D.d} (hp : p ∈ D.U) {z : Vec D.k} (hz : z ∈ upper D.k) :
    M.rep (D.base (p,z)) D.j ≠ 0 ∧ M.chart D.j (D.base (p,z)) = D.F (p,disk z) := by
  have h := (D.divisors p hp _ (disk_mem hz)).mpr (disk_ne z)
  rw [show D.base (p,z) = h.choose from dif_pos h]
  exact h.choose_spec.2

theorem continuousOn_base : ContinuousOn (M.point ∘ D.base) (D.U ×ˢ upper D.k) := by
  rintro ⟨p,z⟩ ⟨hp,hz⟩
  apply ContinuousAt.continuousWithinAt
  have ht : ContinuousAt (fun t : Vec D.d × Vec D.k => D.F (t.1,disk t.2)) (p,z) :=
    (D.analytic (p,disk z) ⟨hp,disk_mem hz⟩).continuousAt.comp_of_eq
      (continuousAt_fst.prodMk ((analytic_disk z).continuousAt.comp_of_eq
        (show ContinuousAt Prod.snd (p,z) from continuousAt_snd) rfl)) rfl
  intro V hV
  obtain ⟨W,hW,he⟩ := ((M.eventually_point_iff _ (· ∈ V)).mp hV).in_chart (D.base_spec hp hz).1
  rw [(D.base_spec hp hz).2] at hW
  change ∀ᶠ t in 𝓝 (p,z), M.point (D.base t) ∈ V
  filter_upwards [ht.eventually hW,(D.open_U.prod (isOpen_upper _)).mem_nhds
    (show (p,z) ∈ D.U ×ˢ upper D.k from ⟨hp,hz⟩)] with t h₁ h₂
  obtain ⟨hj,ha⟩ := D.base_spec h₂.1 h₂.2
  apply he (D.base t) hj
  rw [ha]
  exact h₁

theorem curve_base {p : Vec D.d} (hp : p ∈ D.U) {z : Vec D.k} (hz : z ∈ upper D.k)
    (i : Fin D.k) {t : ℂ} (ht : 0 < t.im) :
    M.HolomorphicCurveAt (fun s => D.base (p,Function.update z i s)) t := by
  have h : AnalyticAt ℂ (fun s => Function.update z i s) t := by
    apply analyticAt_pi_iff.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa using (analyticAt_id : AnalyticAt ℂ (fun s : ℂ => s) t)
    · simpa [Function.update_of_ne hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => z j) t)
  have hd : AnalyticAt ℂ (fun s => disk (Function.update z i s)) t := (analytic_disk _).comp h
  have hl : AnalyticAt ℂ (fun s => (p,disk (Function.update z i s))) t := analyticAt_const.prod hd
  have ha := (D.analytic (p,disk (Function.update z i t)) ⟨hp,disk_mem (update_upper hz i ht)⟩).comp_of_eq hl rfl
  have he : ∀ᶠ s in 𝓝 t, M.rep (D.base (p,Function.update z i s)) D.j ≠ 0 ∧
      M.chart D.j (D.base (p,Function.update z i s)) = D.F (p,disk (Function.update z i s)) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds ht] with w hw
    exact D.base_spec hp (update_upper hz i hw)
  exact ⟨D.j,he.mono fun _ h => h.1,ha.congr (he.mono fun _ h => h.2.symm)⟩

theorem exists_lift (hs : M.Smooth) (x : X) :
    ∃ S : HolomorphicSector M x D.K D.k, ∀ (p : D.K) z, z ∈ upper D.k →
      (S.lift (p,z)).proj = M.point (D.base (p,z)) := by
  letI := M.pathConnected_points
  let a : D.K := ⟨D.nonempty_K.choose,D.nonempty_K.choose_spec⟩
  let b := fun _ : Fin D.k => Complex.I
  let γ := PathConnectedSpace.somePath (M.point x) (M.point (D.base (a,b)))
  obtain ⟨S,_,he⟩ := HolomorphicSector.exists_lift hs D.open_U D.convex_U D.subset_U
    (M.point ∘ D.base) D.continuousOn_base (fun _ hp _ hz i _ ht => D.curve_base (D.subset_U hp) hz i ht)
    a b (fun _ => zero_lt_one) ⟨_,.mk γ⟩ rfl
  exact ⟨S,he⟩

omit [IrreducibleSpace X] in
private theorem exists_path {x y : X} (v : Total (M.point x)) (h : v.proj = M.point y) :
    ∃ γ : Path (M.point y) (M.point x), v = ⟨M.point y,.mk γ.symm⟩ := by
  rcases v with ⟨t,a⟩
  change t = M.point y at h
  subst t
  obtain ⟨δ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  exact ⟨δ.symm,by rw [Path.symm_symm]⟩

theorem covered_lift {x : X} {S : HolomorphicSector M x D.K D.k}
    (hS : ∀ (p : D.K) z, z ∈ upper D.k → (S.lift (p,z)).proj = M.point (D.base (p,z)))
    {y : X} (hy : y ∈ D.covered) :
    ∃ (p : D.K) (z : Vec D.k) (γ : Path (M.point y) (M.point x)),
      S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (z i).im) ∧
        (∀ i, |(z i).re| ≤ Real.pi) ∧ M.chart D.j y = D.F (p,disk z) := by
  obtain ⟨hj,p,hp,w,hw,he⟩ := hy
  have hn := (D.divisors _ (D.subset_U hp) w (D.small_subset hw)).mp ⟨y,mem_univ _,hj,he⟩
  obtain ⟨z,rfl,hz,hr⟩ := exists_logarithm hw hn
  have hu : z ∈ upper D.k := fun i => zero_lt_one.trans_le (hz i)
  obtain ⟨hj',he'⟩ := D.base_spec (D.subset_U hp) hu
  have h := (hS ⟨p,hp⟩ z hu).trans (congrArg M.point (eq_of_chart_eq hj' hj (he'.trans he.symm)))
  obtain ⟨γ,hγ⟩ := exists_path _ h
  exact ⟨⟨p,hp⟩,z,γ,hγ,hz,hr,he⟩

end
end ZilberPink.Coordinates.ProjectiveModel.BoundaryChart
