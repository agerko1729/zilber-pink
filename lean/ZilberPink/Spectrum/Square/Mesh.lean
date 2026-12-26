import ZilberPink.Spectrum.Local.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import ZilberPink.Spectrum.Square.Lines

/-!
# Finite tests for the lower microscopic estimate

In this discrete adaptation of §A4 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, the lower estimate is obtained from a limiting
modular family dominated by a minimal one. Here the finite tests
that exclude a fixed deficit are chosen before the competing
family. There is no global upper bound on its widths.
-/

namespace ZilberPink.Spectrum.ModularFamily
open SpectralFamily
open Tensor Filter
open scoped Topology
noncomputable section
variable {J X K : Type*} [Field K] [NumberField K]

open private SpectralFamily.compact_limit from ZilberPink.Spectrum.Limits in
/-- Each width need only be bounded eventually, with a bound
that may depend on the configuration. -/
theorem ultralimit_local (U : Ultrafilter J) (W : J → Config X → ℝ)
    (F : ∀ i, ModularFamily K (W i)) (h : ∀ C, ∃ b : ℝ, ∀ᶠ i in (U : Filter J), W i C ∈ Set.Icc 0 b) :
    ∃ (V : Config X → ℝ) (G : ModularFamily K V), (∀ C, 0 ≤ V C) ∧
      (∀ C, Tendsto (fun i => W i C) U (𝓝 (V C))) ∧
      ∀ C x, Tendsto (fun i => (F i).prices C x) U (𝓝 (G.prices C x)) := by
  have hc (C : Config X) : ∃ w : ℝ, 0 ≤ w ∧ Tendsto (fun i => W i C) U (𝓝 w) := by
    obtain ⟨b, hb⟩ := h C
    obtain ⟨w, hw, ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun i => W i C))
      (Ultrafilter.mem_map.mpr hb)
    exact ⟨w, hw.1, ht⟩
  choose V hV ht using hc
  have hs (C : Config X) : ∃ g : Tensor C.leg K →+* ℝ, MonotoneMap blocked g ∧
      ∀ x, Tendsto (fun i => (F i).prices C x) U (𝓝 (V C * Real.log (g x))) := by
    obtain ⟨_, ⟨g, hg, rfl⟩, hl⟩ := SpectralFamily.compact_limit U bounded_blocked.compact_spectrum
      (fun i => ⇑((F i).eval C)) (fun i => ⟨(F i).eval C, (F i).mono C, rfl⟩)
    refine ⟨g, hg, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, prices]
    have hp : 0 < g x := zero_lt_one.trans_le (by simpa using hg _ _ (bounded_blocked.one hx))
    exact (ht C).mul ((tendsto_pi_nhds.mp hl x).log hp.ne')
  choose g hg hl using hs
  refine ⟨V, ⟨g, hg, ?_⟩, hV, ht, hl⟩
  intro C D p hp x
  exact tendsto_nhds_unique_of_eventuallyEq (hl C x) (hl D (place p x))
    (Eventually.of_forall fun i => (F i).compatible C D p hp x)

abbrev PriceTest (X K : Type*) [Field K] := Σ C : Config X, Tensor C.leg K

variable {W : Config X → ℝ} (H : ModularFamily K W)

/-- A deficit at one test forces a distance discrepancy or an
excess on a finite collection of tests. The size-two common
labels among the tests can bound the widths. -/
theorem finite_lower [PseudoMetricSpace X] (hm : H.IsMinimal) (C : Config X) (x : Tensor C.leg K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Finset (PriceTest X K)) (P : Finset (X × X)) (δ : ℝ), 0 < δ ∧
      ∀ (V : Config X → ℝ) (G : ModularFamily K V),
        (∀ t ∈ S, 0 ≤ V t.1 ∧ G.prices t.1 t.2 ≤ H.prices t.1 t.2 + δ) →
        (∀ p ∈ P, |V (Config.pair p.1 p.2) - dist p.1 p.2| ≤ δ) →
        H.prices C x - ε ≤ G.prices C x := by
  classical
  by_contra! h
  let J := Finset (PriceTest X K) × Finset (X × X) × ℕ
  let e (i : J) := 1 / ((i.2.2:ℝ)+1)
  have hh (i : J) := h i.1 i.2.1 (e i) (by unfold e; positivity)
  choose V G hu hd hf using hh
  let U := Ultrafilter.of (atTop : Filter J)
  have eventually (j : J) : ∀ᶠ i in (U : Filter J), j ≤ i :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le _)
  have hn : Tendsto (fun i : J => i.2.2) U atTop :=
    tendsto_atTop.mpr fun k => (eventually (∅,∅,k)).mono (fun _ hi => hi.2.2)
  have ht : Tendsto e U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
  have hprice (D : Config X) (y : Tensor D.leg K) :
      ∀ᶠ i in (U : Filter J), 0 ≤ V i D ∧ (G i).prices D y ≤ H.prices D y + e i := by
    filter_upwards [eventually ({⟨D,y⟩},∅,0)] with i hi
    exact hu i ⟨D,y⟩ (hi.1 (Finset.mem_singleton_self _))
  have hwidth (D : Config X) : ∃ b : ℝ, ∀ᶠ i in (U : Filter J), V i D ∈ Set.Icc 0 b := by
    refine ⟨(H.prices D 2 + 1) / Real.log 2, ?_⟩
    filter_upwards [hprice D 2, ht.eventually_lt_const zero_lt_one] with i hi hei
    refine ⟨hi.1, (le_div_iff₀ (Real.log_pos (by norm_num))).mpr ?_⟩
    simpa only [prices, map_ofNat] using hi.2.trans (add_le_add_right hei.le _)
  obtain ⟨V', G', hV, hw, hg⟩ := ultralimit_local U V G hwidth
  have hdist (a b : X) : V' (Config.pair a b) = dist a b := by
    have hs : ∀ᶠ i in (U : Filter J), |V i (Config.pair a b) - dist a b| ≤ e i := by
      filter_upwards [eventually (∅,{(a,b)},0)] with i hi
      exact hd i (a,b) (hi.2.1 (Finset.mem_singleton_self _))
    have hl := le_of_tendsto_of_tendsto ((hw (Config.pair a b)).sub_const (dist a b)).abs ht hs
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hl)
  have hle : G'.prices ≤ H.prices := by
    intro D y
    have hl := le_of_tendsto_of_tendsto (hg D y) (ht.const_add (H.prices D y)) ((hprice D y).mono fun _ h => h.2)
    simpa using hl
  have heq := hm V' G' hV hdist hle
  have hbad := le_of_tendsto (hg C x) (Eventually.of_forall (fun i => (hf i).le))
  rw [heq] at hbad
  linarith only [hbad, he]

/-- Convergence of the sites implies convergence of a fixed price. -/
theorem tendsto_price [PseudoMetricSpace X] (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι] (x : Tensor ι K)
    {u : J → ι → X} {p : ι → X} {l : Filter J}
    (h : ∀ i, Tendsto (fun j => u j i) l (𝓝 (p i))) :
    Tendsto (fun j => H.prices (Config.of (u j)) x) l (𝓝 (H.prices (Config.of p) x)) := by
  refine Quotient.inductionOn x fun A => ?_
  let v (j : J) := ∑ i, dist (u j i) (p i) * Real.log (Fintype.card (A.site i))
  have hv : Tendsto v l (𝓝 0) := by
    have ha (i : ι) := ((h i).dist (tendsto_const_nhds (x := p i))).mul_const (Real.log (Fintype.card (A.site i)))
    simpa [v] using tendsto_finsetSum Finset.univ (fun i _ => ha i)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hv.eventually_lt_const he] with j hj
  have hh := H.transport hw A (u j) p
  simp only [hd, ← Real.dist_eq] at hh
  exact hh.trans_lt hj

end
end ZilberPink.Spectrum.ModularFamily

namespace ZilberPink.Spectrum.Micro
open ModularFamily Filter
open scoped Topology
noncomputable section

abbrev Site := ℤ × ℤ

def point (i : Site) : ℂ := ⟨i.1, i.2⟩

def enlarge (d : ℕ) (i : Site) : Site := (d*i.1, d*i.2)

def atScale (d : ℕ) (i : Site) : ℂ := (d:ℝ)⁻¹ • point i

private def round (d : ℕ) (z : ℂ) : Site :=
  (⌊((d:ℝ) • z).re⌋, ⌊((d:ℝ) • z).im⌋)

theorem point_enlarge (d : ℕ) (i : Site) : point (enlarge d i) = (d:ℝ) • point i := by
  apply Complex.ext <;> simp [point, enlarge]

@[simp] theorem atScale_enlarge {d : ℕ} (hd : 0 < d) (i : Site) : atScale d (enlarge d i) = point i := by
  rw [atScale, point_enlarge, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')]

private theorem round_point (d : ℕ) (i : Site) : round d (point i) = enlarge d i := by
  rw [round, ← point_enlarge]
  simp [point]

open private ModularFamily.snap_dist from ZilberPink.Spectrum.Local.Lattice in
private theorem approx (z : ℂ) : Tendsto (fun d : ℕ => atScale d (round d z)) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt (2/ε)
  filter_upwards [eventually_ge_atTop N] with d hd
  have ht : 2/ε < (d:ℝ) := hN.trans_le (Nat.cast_le.mpr hd)
  have hp : 0 < (d:ℝ) := (div_pos (by norm_num) he).trans ht
  apply (mul_lt_mul_iff_right₀ hp).mp
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ he).mp ht)
  rw [← abs_of_pos hp, ← Real.norm_eq_abs, ← dist_smul₀, atScale, smul_inv_smul₀ hp.ne', dist_comm]
  exact ModularFamily.snap_dist _

theorem dist_atScale (d : ℕ) (i j : Site) :
    dist (atScale d i) (atScale d j) = dist (point i) (point j) / d := by
  rw [atScale, atScale, dist_smul₀, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg d), inv_mul_eq_div]

variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ} (H : ModularFamily K W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hm : H.IsMinimal)
include hw hd hm

/-- A single tolerance works on every sufficiently fine square grid.
The lists of integer tests and pairs may vary with the denominator.
No constraints are imposed on the competitor away from the lists. -/
theorem eventually_lattice_lower (C : Config Site) (x : Tensor C.leg K)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ d : ℕ in atTop,
      ∃ (S : Finset (PriceTest Site K)) (P : Finset (Site × Site)),
        ∀ (V : Config Site → ℝ) (G : ModularFamily K V),
          (∀ t ∈ S, 0 ≤ V t.1 ∧ G.prices t.1 t.2 ≤ H.prices (t.1.move (atScale d)) t.2 + δ) →
          (∀ p ∈ P, |V (Config.pair p.1 p.2) - dist (atScale d p.1) (atScale d p.2)| ≤ δ) →
          H.prices (C.move point) x - ε ≤ G.prices (C.move (enlarge d)) x := by
  classical
  obtain ⟨S, P, δ, hδ, hlo⟩ := H.finite_lower hm (C.move point) x he
  let r (d : ℕ) (t : PriceTest ℂ K) : PriceTest Site K := ⟨t.1.move (round d), t.2⟩
  let p (d : ℕ) (z : ℂ × ℂ) := (round d z.1, round d z.2)
  have hS : ∀ᶠ d : ℕ in atTop, ∀ t ∈ S,
      H.prices ((r d t).1.move (atScale d)) (r d t).2 ≤ H.prices t.1 t.2 + δ/2 := by
    apply (eventually_all_finset S).mpr
    intro t _
    have ht := H.tendsto_price hw hd t.2 (fun i => approx (t.1.point i))
    exact ht.eventually_le_const (lt_add_of_pos_right _ (half_pos hδ))
  have hP : ∀ᶠ d : ℕ in atTop, ∀ z ∈ P,
      |dist (atScale d (round d z.1)) (atScale d (round d z.2)) - dist z.1 z.2| ≤ δ/2 := by
    apply (eventually_all_finset P).mpr
    intro z _
    have ht := (((approx z.1).dist (approx z.2)).sub_const (dist z.1 z.2)).abs
    rw [sub_self, abs_zero] at ht
    exact ht.eventually_le_const (half_pos hδ)
  refine ⟨δ/2, half_pos hδ, ?_⟩
  filter_upwards [hS, hP] with d hs hp
  refine ⟨S.image (r d), P.image (p d), fun V G hprice hpair => ?_⟩
  have h' : H.prices (C.move point) x - ε ≤ (G.pull (round d)).prices (C.move point) x := by
    apply hlo (V ∘ Config.move (round d)) (G.pull (round d))
    · intro t ht
      obtain ⟨ha, hb⟩ := hprice (r d t) (Finset.mem_image_of_mem _ ht)
      refine ⟨ha, ?_⟩
      change G.prices (r d t).1 (r d t).2 ≤ _
      linarith only [hb, hs t ht]
    · intro z hz
      simp only [Function.comp_apply, Config.move_pair]
      have hh := hpair (p d z) (Finset.mem_image_of_mem _ hz)
      dsimp only [p] at hh
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2,
        (abs_le.mp (hp z hz)).1, (abs_le.mp (hp z hz)).2]
  refine h'.trans_eq ?_
  exact congrArg (fun u : C.leg → Site => G.prices (Config.of u) x)
    (funext fun i => round_point d (C.point i))

/-- Finite lower estimate for one prescribed lattice test. -/
theorem lattice_lower (C : Config Site) (x : Tensor C.leg K) {ε : ℝ} (he : 0 < ε) :
    ∃ (d : ℕ) (S : Finset (PriceTest Site K)) (P : Finset (Site × Site)) (δ : ℝ),
      0 < d ∧ 0 < δ ∧ ∀ (V : Config Site → ℝ) (G : ModularFamily K V),
        (∀ t ∈ S, 0 ≤ V t.1 ∧ G.prices t.1 t.2 ≤ H.prices (t.1.move (atScale d)) t.2 + δ) →
        (∀ p ∈ P, |V (Config.pair p.1 p.2) - dist (atScale d p.1) (atScale d p.2)| ≤ δ) →
        H.prices (C.move point) x - ε ≤ G.prices (C.move (enlarge d)) x := by
  obtain ⟨δ, hδ, hs⟩ := eventually_lattice_lower H hw hd hm C x he
  obtain ⟨d, hpos, S, P, h⟩ := ((eventually_gt_atTop (0:ℕ)).and hs).exists
  exact ⟨d, S, P, δ, hpos, hδ, h⟩

end
end ZilberPink.Spectrum.Micro

/-!
## A common retained mesh for finitely many tests

In this discrete adaptation of §A4 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, choose the mesh and its open spectral neighborhood before
placing the tested tensors. A finite net suffices because movement
controls the error of snapping each leg to a nearby anchor.
-/

namespace ZilberPink.Spectrum.Square
open Tensor ModularFamily Scaffold
noncomputable section

def box : Set ℂ := {z | z.re ∈ Set.Icc (-1) 2 ∧ z.im ∈ Set.Icc (-1) 2}

theorem square_subset_box : square ⊆ box := by
  rintro z ⟨⟨ha,hb⟩,⟨hc,hd⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem compact_net {A : Set ℂ} (hc : IsCompact A) (h0 : 0 ∈ A) (h1 : 1 ∈ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : Config ℂ) (a : ℂ → C.leg),
      (∀ i, C.point i ∈ A) ∧ (∀ i, a (C.point i) = i) ∧
      C.point (a 0) = 0 ∧ C.point (a 1) = 1 ∧ ∀ x ∈ A, dist (C.point (a x)) x ≤ ε := by
  classical
  obtain ⟨s, hs, hf, hn⟩ := hc.finite_cover_balls hε
  let u := insert (0:ℂ) (insert 1 hf.toFinset)
  have h₀ : (0:ℂ) ∈ u := by simp [u]
  have h₁ : (1:ℂ) ∈ u := by simp [u]
  have : Nontrivial ↥u := ⟨⟨⟨0,h₀⟩, ⟨1,h₁⟩, fun h => zero_ne_one (congrArg Subtype.val h)⟩⟩
  have h (x : ℂ) : ∃ j : u, (x ∈ u → j.val = x) ∧ (x ∈ A → dist j.val x ≤ ε) := by
    by_cases hxu : x ∈ u
    · exact ⟨⟨x,hxu⟩, fun _ => rfl, fun _ => by simpa using hε.le⟩
    by_cases hx : x ∈ A
    · obtain ⟨z, hz, he⟩ := Set.mem_iUnion₂.mp (hn hx)
      exact ⟨⟨z, by simp [u, hz]⟩, fun h => (hxu h).elim, fun _ => (Metric.mem_ball'.mp he).le⟩
    exact ⟨⟨0,h₀⟩, fun h => (hxu h).elim, fun h => (hx h).elim⟩
  choose a ha he using h
  refine ⟨Config.of (fun i : u => i.val), a, ?_, fun i => Subtype.ext (ha _ i.property), ha _ h₀, ha _ h₁, he⟩
  rintro ⟨z,hz⟩
  simp only [u, Finset.mem_insert, hf.mem_toFinset] at hz
  rcases hz with rfl | rfl | hz
  · exact h0
  · exact h1
  exact hs hz

variable {K : Type*} [Field K]

abbrev MeshPoint (C : Config ℂ) (K : Type*) [Field K] :=
  spectrum ((· ≤ ·) : Tensor C.leg K → Tensor C.leg K → Prop)

private theorem log_continuous (C : Config ℂ) (x : Tensor C.leg K) :
    Continuous (fun q : MeshPoint C K => Real.log (q.val x)) := by
  by_cases hx : x = 0
  · have h : ∀ q : MeshPoint C K, q.val x = 0 := by rintro ⟨_,f,_,rfl⟩; exact hx ▸ map_zero f
    simp only [h, Real.log_zero]
    exact continuous_const
  refine ((continuous_apply x).comp continuous_subtype_val).log ?_
  rintro ⟨_,f,hf,rfl⟩
  exact (zero_lt_one.trans_le (by simpa using hf _ _ (Tensor.bounded.one hx))).ne'

variable [NumberField K] {W : Config ℂ → ℝ} (G : ModularFamily K W)

def meshPoint (C : Config ℂ) : MeshPoint C K :=
  ⟨G.eval C, G.eval C, fun _ _ h => G.mono C _ _ (blocked_of_le h), rfl⟩

structure MeshOn (A : Set ℂ) (S : Finset (PriceTest ℂ K)) (δ : ℝ) where
  C : Config ℂ
  anchor : ℂ → C.leg
  inside : ∀ i, C.point i ∈ A
  retract : ∀ i, anchor (C.point i) = i
  zero : C.point (anchor 0) = 0
  one : C.point (anchor 1) = 1
  near : ∀ x ∈ A, dist (C.point (anchor x)) x ≤ δ/4
  positive : 0 < W C
  U : Set (MeshPoint C K)
  openU : IsOpen U
  mem : meshPoint G C ∈ U
  price : ∀ q ∈ U, ∀ t ∈ S, ∀ f : t.1.leg → ℂ, (∀ i, f i ∈ A) →
    |W C * Real.log (q.val (place (anchor ∘ f) t.2)) - G.prices (Config.of f) t.2| ≤ δ
  pair : ∀ q ∈ U, ∀ x ∈ A, ∀ y ∈ A,
    |W C * (Real.log (q.val (wire (anchor x) (anchor y))) / Real.log 2) - dist x y| ≤ δ

private theorem price_radius (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (t : PriceTest ℂ K) : ∃ B : ℝ, ∀ (f g : t.1.leg → ℂ) (ε : ℝ), (∀ i, dist (f i) (g i) ≤ ε) →
      |G.prices (Config.of f) t.2 - G.prices (Config.of g) t.2| ≤ B * ε := by
  obtain ⟨C,x⟩ := t
  refine Quotient.inductionOn x fun A => ?_
  refine ⟨∑ i, Real.log (Fintype.card (A.site i)), fun f g ε h => (G.transport hW A f g).trans ?_⟩
  rw [mul_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hd]
  exact mul_le_mul_of_nonneg_right (h i) (Real.log_natCast_nonneg _)

/-- The neighborhood consists of ordinary spectral points and contains
the modular point supplied by the chosen Euclidean family. -/
theorem exists_mesh_on (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {A : Set ℂ} (hc : IsCompact A) (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (S : Finset (PriceTest ℂ K)) {δ : ℝ} (hδ : 0 < δ) : Nonempty (MeshOn G A S δ) := by
  classical
  choose B hB using fun t : S => price_radius G hW hd t.val
  obtain ⟨b, hb⟩ := Finite.exists_le B
  let M := max 2 b
  have hM : 2 ≤ M := le_max_left _ _
  let ε := δ / (2*M)
  have hε : 0 < ε := by positivity
  have hscale : M * ε = δ/2 := by unfold ε; field_simp
  have hnear : ε ≤ δ/4 := by linarith only [hscale, mul_le_mul_of_nonneg_right hM hε.le]
  obtain ⟨C,a,hi,hr,h₀,h₁,ha⟩ := compact_net hc h0 h1 hε
  have hpos : 0 < W C := by
    rcases (hW C).eq_or_lt with h | h
    · have he := G.pair_width C (a 0) (a 1)
      simp [hd,h₀,h₁,← h] at he
    exact h
  let p := meshPoint G C
  let L (q : MeshPoint C K) (x : Tensor C.leg K) := W C * Real.log (q.val x)
  let D (q : MeshPoint C K) (i j : C.leg) := W C * (Real.log (q.val (wire i j)) / Real.log 2)
  let U := {q | ∀ (t : S) (f : t.val.1.leg → C.leg), |L q (place f t.val.2) - L p (place f t.val.2)| < δ/2}
  let V := {q | ∀ i j, |D q i j - D p i j| < δ/2}
  have hu : IsOpen U := by
    simp only [U, Set.setOf_forall]
    refine isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun f => ?_
    exact isOpen_lt ((continuous_const.mul (log_continuous C _)).sub continuous_const).abs continuous_const
  have hv : IsOpen V := by
    simp only [V, Set.setOf_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt ((continuous_const.mul ((log_continuous C _).div_const _)).sub
      continuous_const).abs continuous_const
  have hp : p ∈ U ∩ V := by simp [U,V,hδ]
  refine ⟨⟨C, a, hi, hr, h₀, h₁, fun x hx => (ha x hx).trans hnear, hpos, U ∩ V, hu.inter hv, hp, ?_, ?_⟩⟩
  · intro q hq t ht f hf
    let g := C.point ∘ (a ∘ f)
    have he : L p (place (a ∘ f) t.2) = G.prices (Config.of g) t.2 :=
      (G.compatible (Config.of g) C (a ∘ f) rfl t.2).symm
    have h₁ := (hq.1 ⟨t,ht⟩ (a ∘ f)).le
    rw [he] at h₁
    have h₂ := hB ⟨t,ht⟩ g f ε (fun i => ha _ (hf i))
    have h₃ : B ⟨t,ht⟩ * ε ≤ δ/2 :=
      (mul_le_mul_of_nonneg_right ((hb _).trans (le_max_right _ _)) hε.le).trans_eq hscale
    exact (abs_sub_le _ (G.prices (Config.of g) t.2) _).trans
      ((add_le_add h₁ (h₂.trans h₃)).trans_eq (add_halves _))
  intro q hq x hx y hy
  have he : D p (a x) (a y) = dist (C.point (a x)) (C.point (a y)) :=
    (G.pair_width C _ _).symm.trans (hd _ _)
  have h₁ := (hq.2 (a x) (a y)).le
  rw [he] at h₁
  have h₂ : |dist (C.point (a x)) (C.point (a y)) - dist x y| ≤ δ/2 := by
    rw [abs_le]
    constructor <;> linarith only [dist_triangle4 x (C.point (a x)) (C.point (a y)) y,
      dist_triangle4 (C.point (a x)) x y (C.point (a y)), dist_comm x (C.point (a x)),
      dist_comm y (C.point (a y)), ha x hx, ha y hy, hnear]
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves _))

abbrev Mesh := MeshOn G box

theorem exists_mesh (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (S : Finset (PriceTest ℂ K)) {δ : ℝ} (hδ : 0 < δ) : Nonempty (Mesh G S δ) :=
  exists_mesh_on G hW hd (A := box) (isCompact_Icc.reProdIm isCompact_Icc)
    (by norm_num [box]) (by norm_num [box]) S hδ

end
end ZilberPink.Spectrum.Square
