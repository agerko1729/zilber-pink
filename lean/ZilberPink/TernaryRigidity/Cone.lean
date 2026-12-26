import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import ZilberPink.TernaryRigidity.Triangle

/-!
# A rational frame around a real ray

This transfers projectivity and uniqueness from the triangle to nearby rational axes.
-/

/-!
## A rational triangle around a real ray

The columns lie in a convex neighborhood of the given vector and
their positive cone contains a neighborhood of it
-/

namespace ZilberPink.HalfTurns
open Matrix Set Filter
open scoped Topology
noncomputable section

structure Cone (v : V3 ℝ) (U : Set (V3 ℝ)) where
  S : M3 ℚ
  det : S.det ≠ 0
  inside : ∀ c : V3 ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i = 1 → (S.map (Rat.castHom ℝ)).mulVec c ∈ U
  pos : ∀ i, 0 < ((S.map (Rat.castHom ℝ))⁻¹.mulVec v) i

private theorem complete_frame {v : V3 ℝ} (hv : v ≠ 0) :
    ∃ a b : V3 ℝ, (cols v a b).det ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  fin_cases i
  · exact ⟨![0, 1, 0], ![0, 0, 1], by simpa [det_fin_three, cols] using hi⟩
  · exact ⟨![0, 0, 1], ![1, 0, 0], by simpa [det_fin_three, cols] using hi⟩
  · exact ⟨![1, 0, 0], ![0, 1, 0], by simpa [det_fin_three, cols] using hi⟩

private theorem real_triangle {v : V3 ℝ} (hv : v ≠ 0) {U : Set (V3 ℝ)} (hU : U ∈ 𝓝 v) :
    ∃ T : M3 ℝ, (∀ i, T.col i ∈ U) ∧ T.det ≠ 0 ∧ ∀ i, 0 < (T⁻¹.mulVec v) i := by
  obtain ⟨a, b, hd⟩ := complete_frame hv
  let T (t : ℝ) := cols (v+t • a) (v+t • b) (v+t • (-(a+b)))
  have hh (w : V3 ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), v+t • w ∈ U := by
    have h : Continuous (fun t : ℝ => v+t • w) := by fun_prop
    exact h.continuousAt (by simpa using hU)
  have ht := ((hh a).and ((hh b).and (hh (-(a+b))))).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨t,⟨ha, hb, hc⟩, hn⟩ := (ht.and self_mem_nhdsWithin).exists
  change t ≠ 0 at hn
  have hd' : (T t).det ≠ 0 := by
    have he : (T t).det = 3*t^2*(cols v a b).det := by
      simp [T, det_fin_three, cols]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hd
  refine ⟨T t, fun i => ?_, hd', fun i => ?_⟩
  · fin_cases i
    · exact ha
    · exact hb
    exact hc
  have he : (T t).mulVec (fun _ => 1/3) = v := by
    rw [show T t = cols _ _ _ from rfl, cols_mul]
    module
  have hp := congrArg (T t)⁻¹.mulVec he
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd'), one_mulVec] at hp
  rw [← hp]
  norm_num

theorem exists_cone {v : V3 ℝ} {U : Set (V3 ℝ)} (hv : v ≠ 0) (hU : U ∈ 𝓝 v) :
    Nonempty (Cone v U) := by
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨T, ht, hd, hp⟩ := real_triangle hv (Metric.ball_mem_nhds v hr)
  have hc : ∀ᶠ S in 𝓝 T, ∀ i, S.col i ∈ Metric.ball v r := eventually_all.mpr fun i => by
    have h : Continuous (fun S : M3 ℝ => S.col i) := continuous_pi fun j =>
      (continuous_apply i).comp (continuous_apply j)
    exact h.continuousAt (Metric.isOpen_ball.mem_nhds (ht i))
  have hi : ContinuousAt Inv.inv T := continuousAt_matrix_inv T (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hd)
  have hq : ∀ᶠ S in 𝓝 T, ∀ i, 0 < (S⁻¹.mulVec v) i := eventually_all.mpr fun i => by
    have h : Continuous (fun S : M3 ℝ => (S.mulVec v) i) :=
      (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
    exact (h.continuousAt.comp hi).eventually (lt_mem_nhds (hp i))
  have hn := continuous_id.matrix_det.continuousAt.eventually_ne hd
  have hD : DenseRange (fun S : M3 ℚ => S.map (Rat.castHom ℝ)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨_,⟨hc', hn', hp'⟩,⟨S, rfl⟩⟩ := mem_closure_iff_nhds.mp (hD T) _ (hc.and (hn.and hq))
  have hs : S.det ≠ 0 := by
    change ((Rat.castHom ℝ).mapMatrix S).det ≠ 0 at hn'
    rwa [← RingHom.map_det, map_ne_zero] at hn'
  refine ⟨⟨S, hs, fun c he hh => hu ?_, hp'⟩⟩
  let B := S.map (Rat.castHom ℝ)
  have eqn : B.mulVec c = ∑ i, c i • B.col i := by
    ext j
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  change B.mulVec c ∈ Metric.ball v r
  rw [eqn]
  exact (convex_ball v r).sum_mem (fun i _ => he i) hh (fun i _ => hc' i)

end
end ZilberPink.HalfTurns

/-!
## Rational points of the triangle

Use nonzero natural triples as homogeneous coordinates.
Normalizing by their sum picks the representative inside the triangle
-/

namespace ZilberPink.HalfTurns.Cone
open Matrix Set Filter ProjectiveTriangle
open scoped Topology
noncomputable section
variable {v : V3 ℝ} {U : Set (V3 ℝ)} (C : Cone v U)

abbrev real (w : V3 ℚ) : V3 ℝ := fun i => w i

theorem col_mem (i : Fin 3) : real (C.S.col i) ∈ U := by
  have h := C.inside (Pi.single i 1) (fun j => by simp [Pi.single_apply]; split <;> norm_num)
    (by simp)
  rwa [mulVec_single_one] at h

def mass (p : Point) := p.1+p.2.1+p.2.2

theorem mass_pos {p : Point} (hp : p ≠ (0, 0, 0)) : 0 < mass p := by
  rcases p with ⟨x, y, z⟩
  simp only [ne_eq, Prod.mk.injEq] at hp
  change 0 < x+y+z
  omega

def point (p : Point) : V3 ℚ := (mass p : ℚ)⁻¹ • C.S.mulVec (seed ℚ p)

theorem point_mem {p : Point} (hp : p ≠ (0, 0, 0)) : real (C.point p) ∈ U := by
  have he : real (C.point p) = (C.S.map (Rat.castHom ℝ)).mulVec ((mass p : ℝ)⁻¹ • seed ℝ p) := by
    ext i
    simp [point, real, seed, mulVec, dotProduct, Fin.sum_univ_three]
    ring
  rw [he]
  have ht : 0 < (mass p : ℝ) := Nat.cast_pos.mpr (mass_pos hp)
  refine C.inside _ (fun i => mul_nonneg (inv_nonneg.mpr ht.le) ?_) ?_
  · fin_cases i <;> simp [seed]
  simp only [Pi.smul_apply, smul_eq_mul,←Finset.mul_sum]
  rw [show ∑ i, seed ℝ p i = mass p by simp [seed, Fin.sum_univ_three, mass]]
  exact inv_mul_cancel₀ ht.ne'

theorem point_ne {p : Point} (hp : p ≠ (0, 0, 0)) : C.point p ≠ 0 := by
  have ht : (mass p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mass_pos hp).ne'
  apply smul_ne_zero (inv_ne_zero ht)
  intro h
  have he := congrArg C.S⁻¹.mulVec h
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr C.det), one_mulVec, mulVec_zero] at he
  have hh : ∑ i, seed ℚ p i = (mass p : ℚ) := by simp [seed, Fin.sum_univ_three, mass]
  rw [he] at hh
  exact ht (by simpa using hh.symm)

private theorem positive_seed (w : V3 ℚ) (hw : ∀ i, 0 < w i) :
    ∃ p ≠ (0, 0, 0), ∃ t : ℚ, 0 < t ∧ w = t • seed ℚ p := by
  let d := ∏ i, (w i).den
  have hd : 0 < (d : ℚ) := Nat.cast_pos.mpr (Finset.prod_pos fun i _ => (w i).den_pos)
  have hi (i : Fin 3) : ∃ a : ℕ, (d : ℚ) * w i = a := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ i)
    change d = (w i).den * k at hk
    have hm : (((w i).num.toNat : ℕ) : ℚ) = (w i).num := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr (hw i)).le
    refine ⟨k*(w i).num.toNat, ?_⟩
    rw [hk, Nat.cast_mul, Nat.cast_mul, hm]
    have hh := (div_eq_iff (Nat.cast_ne_zero.mpr (w i).den_ne_zero)).mp (w i).num_div_den
    rw [hh]
    ring
  choose a ha using hi
  let p : Point := (a 0, a 1, a 2)
  have he : (d : ℚ) • w = seed ℚ p := by
    ext i
    change (d : ℚ)*w i = _
    rw [ha]
    fin_cases i <;> rfl
  have hp : p ≠ (0, 0, 0) := by
    intro h
    rw [h] at he
    exact (mul_pos hd (hw 0)).ne' (congrFun he 0)
  exact ⟨p, hp, _, inv_pos.mpr hd, by rw [←he, inv_smul_smul₀ hd.ne']⟩

theorem near_seed :
    ∀ᶠ x in 𝓝 v, ∀ w : V3 ℚ, real w = x →
      ∃ p ≠ (0, 0, 0), ∃ t : ℚ, 0 < t ∧ w = t • C.S.mulVec (seed ℚ p) := by
  let S := C.S.map (Rat.castHom ℝ)
  have hS : S.det ≠ 0 := by
    change ((Rat.castHom ℝ).mapMatrix C.S).det ≠ 0
    rw [←RingHom.map_det, map_ne_zero]
    exact C.det
  have h : ∀ᶠ x in 𝓝 v, ∀ i, 0 < (S⁻¹.mulVec x) i := eventually_all.mpr fun i => by
    have h : Continuous (fun x : V3 ℝ => (S⁻¹.mulVec x) i) :=
      (continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id)
    exact h.continuousAt.eventually (lt_mem_nhds (C.pos i))
  filter_upwards [h] with x hx w hw
  let a := C.S⁻¹.mulVec w
  have ha : C.S.mulVec a = w := by
    rw [show a = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr C.det), one_mulVec]
  have he : S.mulVec (real a) = x := by
    rw [←hw,←ha]
    exact funext fun i => ((Rat.castHom ℝ).map_mulVec C.S a i).symm
  rw [←he, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS), one_mulVec] at hx
  obtain ⟨p, hp, t, ht, hp'⟩ := positive_seed a (fun i => Rat.cast_pos.mp (hx i))
  exact ⟨p, hp, t, ht, by rw [←ha, hp', mulVec_smul]⟩

theorem near :
    ∀ᶠ x in 𝓝 v, ∀ w : V3 ℚ, real w = x →
      ∃ p ≠ (0, 0, 0), ∃ t : ℚ, 0 < t ∧ w = t • C.point p := by
  filter_upwards [C.near_seed] with x hx w hw
  obtain ⟨p, hp, t, ht, he⟩ := hx w hw
  have hn : 0 < (mass p : ℚ) := Nat.cast_pos.mpr (mass_pos hp)
  refine ⟨p, hp, _, mul_pos ht hn, ?_⟩
  rw [point, smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one, he]

end
end ZilberPink.HalfTurns.Cone

/-!
## The vertices and barycenter form a rational projective frame
-/

namespace ZilberPink.HalfTurns.Cone
open Matrix ProjectiveTriangle Set Filter
open scoped Topology
noncomputable section
variable {v : V3 ℝ} {U : Set (V3 ℝ)} (C : Cone v U) (K : Type) [Field K] [CharZero K]

abbrev castPoint (p : Point) : V3 K := fun i => C.point p i

theorem castPoint_eq (p : Point) :
    C.castPoint K p = (mass p : K)⁻¹ • (C.S.map (Rat.castHom K)).mulVec (seed K p) := by
  ext i
  simp [castPoint, point, seed, mulVec, dotProduct, Fin.sum_univ_three]

theorem castPoint_ne {p : Point} (hp : p ≠ (0, 0, 0)) : C.castPoint K p ≠ 0 := by
  intro he
  exact C.point_ne hp (funext fun i => Rat.cast_eq_zero.mp (congrFun he i))

theorem axes_eq : axes (C.castPoint K) = C.S.map (Rat.castHom K) := by
  unfold axes
  simp only [castPoint_eq]
  ext i j
  fin_cases j <;> simp [cols, seed, mass, mulVec, dotProduct, Fin.sum_univ_three]

theorem axes_det : (axes (C.castPoint K)).det ≠ 0 := by
  rw [axes_eq]
  change ((Rat.castHom K).mapMatrix C.S).det ≠ 0
  rw [←RingHom.map_det, map_ne_zero]
  exact C.det

theorem middle_eq : middle (C.castPoint K) = fun _ => (3:K)⁻¹ := by
  rw [middle, castPoint_eq,←axes_eq, mulVec_smul, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (C.axes_det K)), one_mulVec]
  ext i
  fin_cases i <;> simp [seed, mass]

theorem frame : Frame (C.castPoint K) :=
  ⟨C.axes_det K, by rw [middle_eq]; intro i; norm_num⟩

/-- Every nonempty open set contains a triple of rational basis vectors and their barycenter. -/
theorem exists_frame (hU : U ∈ 𝓝 v) :
    ∃ f : Point → V3 ℚ, (∀ p ≠ (0, 0, 0), real (f p) ∈ U) ∧
      Frame (fun p i => (f p i : K)) := by
  obtain ⟨w, hw, hn⟩ : ∃ w, U ∈ 𝓝 w ∧ w ≠ 0 := by
    by_cases h : v ≠ 0
    · exact ⟨v, hU, h⟩
    have h' : v = 0 := not_ne_iff.mp h
    subst v
    exact ((eventually_eventually_nhds.mpr hU).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ)) |>.and self_mem_nhdsWithin).exists
  obtain ⟨C⟩ := exists_cone hn hw
  exact ⟨C.point, fun _ hp => C.point_mem hp, C.frame K⟩

end
end ZilberPink.HalfTurns.Cone

namespace ZilberPink.HalfTurns
open Matrix ProjectiveTriangle Filter
open scoped Topology
noncomputable section

theorem Frame.eventually_frame {K I : Type} [NontriviallyNormedField K]
    {f : Point → V3 K} (hf : Frame f) {l : Filter I} {g : I → Point → V3 K}
    (h : ∀ p, p = X ∨ p = Y ∨ p = O ∨ p = D → Tendsto (fun i => g i p) l (𝓝 (f p))) :
    ∀ᶠ i in l, Frame (g i) := by
  have ha : Tendsto (fun i => axes (g i)) l (𝓝 (axes f)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun k => ?_
    fin_cases k
    · exact ((continuous_apply j).tendsto _).comp (h X (by simp))
    · exact ((continuous_apply j).tendsto _).comp (h Y (by simp))
    exact ((continuous_apply j).tendsto _).comp (h O (by simp))
  have hd := ((continuous_id.matrix_det.tendsto _).comp ha).eventually_ne hf.det
  have hi := (continuousAt_matrix_inv (axes f) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hf.det)).tendsto.comp ha
  have ht : Continuous (fun z : M3 K × V3 K => z.1.mulVec z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hm : Tendsto (fun i => middle (g i)) l (𝓝 (middle f)) :=
    (ht.tendsto _).comp (hi.prodMk_nhds (h D (by simp)))
  have hp := eventually_all.mpr fun j => (((continuous_apply j).tendsto _).comp hm).eventually_ne (hf.mid j)
  exact (hd.and hp).mono fun _ hh => ⟨hh.1, hh.2⟩

end
end ZilberPink.HalfTurns

/-!
## Local projectivity on rational axes

Convergence is in the coefficient field, while neighborhoods of the
axes are real. Each rational axis has its own eventual equality
-/

namespace ZilberPink.HalfTurns
open Matrix ProjectiveTriangle Set Filter
open scoped Topology
noncomputable section

abbrev castVec (K : Type) [Field K] [CharZero K] (w : V3 ℚ) : V3 K := fun j => w j

theorem castVec_smul (K : Type) [Field K] [CharZero K] (t : ℚ) (w : V3 ℚ) :
    castVec K (t • w) = (t : K) • castVec K w := funext fun _ => Rat.cast_mul _ _

theorem dependent_cast (K : Type) [Field K] [CharZero K] (a b c : V3 ℚ) :
    Dependent (castVec K a) (castVec K b) (castVec K c) ↔ Dependent a b c := by
  rw [dependent_iff, dependent_iff]
  have he : cols (castVec K a) (castVec K b) (castVec K c) = (Rat.castHom K).mapMatrix (cols a b c) := by
    ext i j
    fin_cases j <;> rfl
  rw [he,← RingHom.map_det, map_eq_zero]

theorem Dependent.smul {K : Type} [Field K] {a b c : V3 K} (h : Dependent a b c) (t u v : K) :
    Dependent (t • a) (u • b) (v • c) := by
  rw [dependent_iff] at h ⊢
  have he : cols (t • a) (u • b) (v • c) = cols a b c * diagonal ![t, u, v] := by
    ext i j
    rw [mul_diagonal]
    fin_cases j <;> simp [cols, mul_comm]
  rw [he, det_mul, h, zero_mul]

variable {K I : Type} [NontriviallyNormedField K] [CharZero K]
  {v : V3 ℝ} {U : Set (V3 ℝ)} {l : Filter I} (B : V3 ℚ → I → V3 K)

/-- The projective equality is eventual separately for each rational vector. -/
theorem projective_near (hv : v ≠ 0) (hU : U ∈ 𝓝 v)
    (hb : ∀ w : V3 ℚ, Cone.real w ∈ U → w ≠ 0 → Tendsto (B w) l (𝓝 (castVec K w)))
    (hd : ∀ a b c : V3 ℚ, Cone.real a ∈ U → Cone.real b ∈ U → Cone.real c ∈ U →
      a ≠ 0 → b ≠ 0 → c ≠ 0 → Dependent a b c → ∀ᶠ i in l, Dependent (B a i) (B b i) (B c i))
    (hp : ∀ a b : V3 ℚ, Cone.real a ∈ U → Cone.real b ∈ U → a ≠ 0 → b ≠ 0 →
      (∃ t : ℚ, 0 < t ∧ a = t • b) → ∀ᶠ i in l, ∃ t : K, B a i = t • B b i) :
    ∃ A : I → M3 K, (∀ᶠ i in l, (A i).det ≠ 0) ∧ ∃ T ∈ 𝓝 v, T ⊆ U ∧
      ∀ w : V3 ℚ, Cone.real w ∈ T → ∀ᶠ i in l, ∃ a : K, a ≠ 0 ∧ B w i = a • (A i).mulVec (castVec K w) := by
  obtain ⟨C⟩ := exists_cone hv hU
  let f := fun i p => if p = (0, 0, 0) then 0 else B (C.point p) i
  have hf {p} (h : p ≠ (0, 0, 0)) (i) : f i p = B (C.point p) i := if_neg h
  have ht {p} (h : p ≠ (0, 0, 0)) : Tendsto (fun i => f i p) l (𝓝 (C.castPoint K p)) := by
    simp only [hf h]
    exact hb _ (C.point_mem h) (C.point_ne h)
  have hF := (C.frame K).eventually_frame (g := f) (fun p h => ht (by rcases h with rfl | rfl | rfl | rfl <;> decide))
  have hn (p) (h : p ≠ (0, 0, 0)) := (ht h).eventually_ne (C.castPoint_ne K h)
  have hl (p q r) (h : Dependent (seed K p) (seed K q) (seed K r)) :
      ∀ᶠ i in l, Dependent (f i p) (f i q) (f i r) := by
    by_cases h₁ : p = (0, 0, 0)
    · exact .of_forall fun i => ⟨1, 0, 0, by simp, by simp [f, h₁]⟩
    by_cases h₂ : q = (0, 0, 0)
    · exact .of_forall fun i => ⟨0, 1, 0, by simp, by simp [f, h₂]⟩
    by_cases h₃ : r = (0, 0, 0)
    · exact .of_forall fun i => ⟨0, 0, 1, by simp, by simp [f, h₃]⟩
    simp only [hf h₁, hf h₂, hf h₃]
    apply hd _ _ _ (C.point_mem h₁) (C.point_mem h₂) (C.point_mem h₃)
      (C.point_ne h₁) (C.point_ne h₂) (C.point_ne h₃)
    apply (dependent_cast K _ _ _).mp
    change Dependent (C.castPoint K p) (C.castPoint K q) (C.castPoint K r)
    simp only [Cone.castPoint_eq]
    exact (dep_mul _ h).smul _ _ _
  let S := axes (C.castPoint K)
  have hS : IsUnit S.det := isUnit_iff_ne_zero.mpr (C.axes_det K)
  let A i := chart (f i) * S⁻¹
  have hA : ∀ᶠ i in l, (A i).det ≠ 0 := hF.mono fun i hi => by
    rw [show A i = _ from rfl, det_mul]
    exact mul_ne_zero hi.chart_det (S.isUnit_nonsing_inv_det hS).ne_zero
  have hT := (show ∀ᶠ x in 𝓝 v, x ∈ U from hU).and C.near
  refine ⟨A, hA, _, hT, fun _ hx => hx.1, fun w hw => ?_⟩
  obtain ⟨p, hp', t, ht', he⟩ := hw.2 w rfl
  have hwn : w ≠ 0 := he.symm ▸ smul_ne_zero ht'.ne' (C.point_ne hp')
  have hk : (t:K) ≠ 0 := Rat.cast_ne_zero.mpr ht'.ne'
  have hm : (Cone.mass p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Cone.mass_pos hp').ne'
  have hw' : castVec K w = (t:K) • C.castPoint K p := by rw [he, castVec_smul]
  have hz := (hb w hw.1 hwn).eventually_ne (hw'.symm ▸ smul_ne_zero hk (C.castPoint_ne K hp'))
  filter_upwards [hp w _ hw.1 (C.point_mem hp') hwn (C.point_ne hp') ⟨t, ht', he⟩,
    chart_projective hF hn hl p hp', hz] with i hi hu hne
  obtain ⟨x, hx⟩ := hi
  obtain ⟨y, hy⟩ := hu
  rw [hf hp'] at hy
  have hV : (A i).mulVec (castVec K w) = (t:K) • (Cone.mass p : K)⁻¹ • (chart (f i)).mulVec (seed K p) := by
    rw [hw', C.castPoint_eq,← C.axes_eq, mulVec_smul, mulVec_smul, mulVec_mulVec,
      show A i * axes (C.castPoint K) = chart (f i) by rw [show A i = _ from rfl, mul_assoc,
        nonsing_inv_mul _ hS, mul_one]]
  let a := x*y*(Cone.mass p : K)/(t:K)
  have ha : B w i = a • (A i).mulVec (castVec K w) := by
    rw [hx, hy, hV, smul_smul, smul_smul, smul_smul]
    congr 1
    unfold a
    field_simp
  exact ⟨a, fun h => hne (by rw [ha, h, zero_smul]), ha⟩

end
end ZilberPink.HalfTurns

/-!
## Projective uniqueness on overlaps of two axis charts
-/

namespace ZilberPink.HalfTurns
open Matrix Filter ProjectiveTriangle
open scoped Topology
noncomputable section
variable {K : Type} [Field K]

theorem Frame.unique {f : Point → V3 K} (h : Frame f) {A B : M3 K} (hB : B.det ≠ 0)
    (ht : ∀ p, p = X ∨ p = Y ∨ p = O ∨ p = D → ∃ a : K, a ≠ 0 ∧ A.mulVec (f p) = a • B.mulVec (f p)) :
    ∃ a : K, a ≠ 0 ∧ A = a • B := by
  obtain ⟨x, _, hx⟩ := ht X (by simp)
  obtain ⟨y, _, hy⟩ := ht Y (by simp)
  obtain ⟨z, _, hz⟩ := ht O (by simp)
  obtain ⟨u, hu, he⟩ := ht D (by simp)
  let d := ![x, y, z]
  have hm : A * axes f = B * axes f * diagonal d := by
    unfold axes
    rw [←mul_cols,←mul_cols, hx, hy, hz]
    ext i j
    rw [mul_diagonal]
    fin_cases j <;> simp [cols, d, mul_comm]
  have hd := isUnit_iff_ne_zero.mpr h.det
  have hd' : IsUnit (B * axes f).det := by
    rw [det_mul]
    exact (isUnit_iff_ne_zero.mpr hB).mul hd
  have hmid : (axes f).mulVec (middle f) = f D := by
    rw [middle, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
  have hh : (B * axes f).mulVec ((diagonal d).mulVec (middle f)) = (B * axes f).mulVec (u • middle f) := by
    rw [mulVec_mulVec,←hm, mulVec_smul,←mulVec_mulVec,←mulVec_mulVec, hmid, he]
  have hh' := (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hd')) hh
  have hk (j) : d j = u := by
    have hj := congrFun hh' j
    rw [mulVec_diagonal] at hj
    exact mul_right_cancel₀ (h.mid j) hj
  refine ⟨u, hu, ?_⟩
  have hsame : A * axes f = (u • B) * axes f := by
    rw [hm, smul_mul]
    ext i j
    rw [mul_diagonal, hk]
    exact mul_comm _ _
  simpa only [mul_assoc, mul_nonsing_inv _ hd, mul_one] using congrArg (· * (axes f)⁻¹) hsame

/-- Pointwise eventual agreement suffices since only four points are needed. -/
theorem projective_unique [CharZero K] {I : Type} {l : Filter I}
    {A B : I → M3 K} {v : V3 ℝ} {U : Set (V3 ℝ)} (hU : U ∈ 𝓝 v)
    (hB : ∀ᶠ i in l, (B i).det ≠ 0)
    (h : ∀ w : V3 ℚ, Cone.real w ∈ U → ∀ᶠ i in l,
      ∃ a : K, a ≠ 0 ∧ (A i).mulVec (castVec K w) = a • (B i).mulVec (castVec K w)) :
    ∀ᶠ i in l, ∃ a : K, a ≠ 0 ∧ A i = a • B i := by
  obtain ⟨f, hf, hg⟩ := Cone.exists_frame K hU
  have ht p (hp : p ≠ (0, 0, 0)) := h (f p) (hf p hp)
  filter_upwards [hB, ht X (by decide), ht Y (by decide), ht O (by decide), ht D (by decide)]
    with i hi hx hy ho hd
  apply hg.unique hi
  rintro p (rfl | rfl | rfl | rfl) <;> assumption

end
end ZilberPink.HalfTurns
