import ZilberPink.DetectorOrbitBound
import ZilberPink.OrbitLoss.Filtration
import ZilberPink.PeriodBounds.Loci
import ZilberPink.UFSubvarietyModel

/-!
# A matrix equation for centered local solutions

The matrices at different centers need not satisfy a cocycle identity.
They are normalized to the identity and solve the same right Pfaffian
equation. This suffices for recentering horizontal germs.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Matrix Set EndHodge
open scoped Topology Matrix.Norms.Elementwise
open private basisMatrix derivative_expansion range_columns from ZilberPink.PeriodBounds.Forms
noncomputable section

variable {d r n : ℕ}

structure Pfaffian (B : ModelObj) (F : B.X → B.X → Mat r)
    (u : Fin n → B.X → ℂ) (A : B.X → Fin n → Mat r) : Prop where
  origin : ∀ x, F x x = 1
  coord : ∀ i, Scalar B (u i)
  matrix : ∀ j a b, Scalar B (fun y => A y j a b)
  equation : ∀ {e : ℕ} (g : Vec e → B.X), B.M.Plot g →
    let U := F (g 0) ∘ g
    AnalyticAt ℂ U 0 ∧ ∀ᶠ t in 𝓝 0, ∀ v,
      fderiv ℂ U t v = U t * ∑ i, (fderiv ℂ (u i ∘ g) t v) • A (g t) i

def Images (B : ModelObj) (F : B.X → B.X → Mat r) (d : ℕ) (R : B.X → Submodule ℂ (Mat r)) : Prop :=
  ∀ x, ∃ Q : B.M.LocalPlot univ x d,
    let U := F x ∘ Q.g
    AnalyticAt ℂ U 0 ∧ ∀ᶠ t in 𝓝 0,
      (fderiv ℂ U t).toLinearMap.range = (R (Q.g t)).map (LinearMap.mulLeft ℂ (U t))

variable {B C : ModelObj} {U : B.X → B.X → Mat r}
  {u : Fin n → B.X → ℂ} {A : B.X → Fin n → Mat r} {M : B.X → Mat r}

theorem Pfaffian.pullback (h : Pfaffian B U u A) {f : C.X → B.X}
    (hf : C.M.RegularInCharts B.M f) :
    Pfaffian C (fun x y => U (f x) (f y)) (fun i => u i ∘ f) (A ∘ f) where
  origin x := h.origin (f x)
  coord i := (h.coord i).comp hf
  matrix j a b := (h.matrix j a b).comp hf
  equation g hg := h.equation (f ∘ g) (hf.preservesPlots hg)

theorem Pfaffian.gauge (h : Pfaffian B U u A) (hM : RegularMatrix B M) (hn : ∀ x, (M x).det ≠ 0) :
    ∃ (u' : Fin (n+r*r) → B.X → ℂ) (A' : B.X → Fin (n+r*r) → Mat r),
      Pfaffian B (fun x y => (M x)⁻¹ * U x y * M y) u' A' := by
  let b := Fin.append u (fun i y => pack (M y) i)
  let H (y : B.X) := Fin.append (fun i => (M y)⁻¹ * A y i * M y)
    (fun i => (M y)⁻¹ * basisMatrix i)
  have hi := hM.inv hn
  refine ⟨b, H, fun y => by rw [h.origin, mul_one, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn y))], ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa only [b, Fin.append_left] using h.coord i
    simp only [b, Fin.append_right]
    exact hM _ _
  · refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simp only [H, Fin.append_left]
      exact (hi.mul (show RegularMatrix B (fun y => A y i) from h.matrix i)).mul hM
    simp only [H, Fin.append_right]
    exact hi.mul (RegularMatrix.const B (basisMatrix i))
  intro d g hg
  let F := U (g 0) ∘ g
  let G := M ∘ g
  let C := (G 0)⁻¹
  obtain ⟨hf, hd⟩ := h.equation g hg
  have ha := hM.analytic hg
  have he : (fun y => (M (g 0))⁻¹ * U (g 0) y * M y) ∘ g = fun t => C * (F t * G t) := by
    funext t
    simp only [C, G, F, Function.comp_apply, mul_assoc]
  rw [he]
  let μ : Mat r →L[ℂ] Mat r →L[ℂ] Mat r := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℂ (Mat r)))
  refine ⟨((μ C).analyticAt _).comp ((μ.analyticAt_bilinear _).comp (hf.prod ha)), ?_⟩
  filter_upwards [hd, hf.eventually_analyticAt, ha.eventually_analyticAt] with t ht hf ha v
  let R := ∑ i, fderiv ℂ (u i ∘ g) t v • A (g t) i
  have hs : (∑ i, fderiv ℂ (b i ∘ g) t v • H (g t) i) =
      (G t)⁻¹ * R * G t + (G t)⁻¹ * fderiv ℂ G t v := by
    rw [Fin.sum_univ_add, ← derivative_expansion ha.differentiableAt v]
    simp only [R, H, b, Fin.append_left, Fin.append_right, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
    rfl
  have hk := μ.hasFDerivAt_of_bilinear hf.differentiableAt.hasFDerivAt ha.differentiableAt.hasFDerivAt
  have hh : fderiv ℂ (fun t => C * (F t * G t)) t v =
      C * (F t * fderiv ℂ G t v + fderiv ℂ F t v * G t) :=
    DFunLike.congr_fun ((μ C).hasFDerivAt.comp t hk).fderiv v
  have hu : G t * (G t)⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn (g t)))
  rw [hh, hs, show fderiv ℂ F t v = F t * R from ht v]
  simp only [mul_add, mul_assoc, ← mul_assoc (G t) (G t)⁻¹, hu, one_mul, add_comm]

private theorem Pfaffian.images (h : Pfaffian B U u A) (v : Fin d → Fin n → B.X → ℂ)
    (hv : ∀ k i, Scalar B (v k i))
    (hq : ∀ x, ∃ Q : B.M.LocalPlot univ x d, ∀ᶠ t in 𝓝 0, ∀ k i,
      fderiv ℂ (u i ∘ Q.g) t (Pi.single k 1) = v k i (Q.g t)) :
    ∃ D : B.X → Fin d → Mat r, RegularColumns B D ∧ Images B U d (columnSpan D) := by
  let D := fun x k => ∑ i, (v k i x) • A x i
  refine ⟨D,?_,fun x => ?_⟩
  · intro k a b
    change Scalar B (fun y => D y k a b)
    simp only [D, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Scalar.sum _ fun i _ => (hv k i).mul (h.matrix i a b)
  obtain ⟨Q, hQ⟩ := hq x
  obtain ⟨ha, he⟩ := h.equation Q.g Q.plot
  rw [Q.center] at ha he
  refine ⟨Q, ha, ?_⟩
  filter_upwards [he, hQ] with t ht ht'
  apply range_columns
  intro k
  change fderiv ℂ (U x ∘ Q.g) t (Pi.single k 1) = _
  rw [ht]
  simp only [D, ht']

theorem Pfaffian.patch_images (h : Pfaffian B U u A) (Y : Subvariety B.X) :
    ∃ (P : Patch B Y) (D : P.piece.B.X → Fin (Order.height Y).toNat → Mat r),
      RegularColumns P.piece.B D ∧
      Images P.piece.B (fun x y => U (P.piece.val x) (P.piece.val y)) (Order.height Y).toNat (columnSpan D) := by
  obtain ⟨P, v, hv, hq⟩ := exists_columns Y h.coord
  exact ⟨P, (h.pullback P.piece.regular).images v hv hq⟩

/-- A germ with constant centered solution annihilates the Pfaffian
form. The same form governs solutions based at nearby points. -/
theorem Pfaffian.recenter (h : Pfaffian B U u A) {g : Vec d → B.X} (hg : B.M.Plot g)
    (hh : ∀ᶠ t in 𝓝 0, U (g 0) (g t) = 1) :
    ∀ᶠ s in 𝓝 0, ∀ᶠ t in 𝓝 0, U (g s) (g (s+t)) = 1 := by
  have hz : ∀ᶠ t in 𝓝 0, ∀ v, ∑ i, fderiv ℂ (u i ∘ g) t v • A (g t) i = 0 := by
    filter_upwards [hh.eventually_nhds, (h.equation g hg).2] with t ht he v
    have hu : U (g 0) ∘ g =ᶠ[𝓝 t] fun _ => 1 := ht
    have hd : fderiv ℂ (U (g 0) ∘ g) t = 0 :=
      hu.fderiv_eq.trans (hasFDerivAt_const (𝕜 := ℂ) (1 : Mat r) t).fderiv
    simpa only [hd, zero_apply, hu.eq_of_nhds, one_mul] using (he v).symm
  filter_upwards [hz.eventually_nhds, hg.eventually_plot] with s hs hplot
  let F := fun t => U (g s) (g (s+t))
  obtain ⟨ha, he⟩ := h.equation (fun t => g (s+t)) hplot
  simp only [add_zero] at ha he
  have ht : Tendsto (fun t => s + t) (𝓝 0) (𝓝 s) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun t => s + t)).tendsto 0
  have hd : ∀ᶠ t in 𝓝 0, fderiv ℂ F t = 0 := by
    filter_upwards [ht.eventually hs, he] with t ht he
    apply ContinuousLinearMap.ext
    intro v
    have hi (i) : fderiv ℂ (u i ∘ fun t => g (s+t)) t = fderiv ℂ (u i ∘ g) (s+t) :=
      fderiv_comp_add_left (f := u i ∘ g) s
    simpa only [hi, ht v, mul_zero, zero_apply] using he v
  obtain ⟨R, hR, hb⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and hd)
  filter_upwards [Metric.ball_mem_nhds 0 hR] with t ht
  have hh : F t = F 0 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hy => (hb hy).1.differentiableAt.differentiableWithinAt) (fun _ hy => (hb hy).2)
    ht (Metric.mem_ball_self hR)
  simpa only [F, add_zero, h.origin] using hh

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Regular functions and vertical derivatives -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Matrix Filter
open scoped Topology Matrix.Norms.Elementwise
open private μ tangent_mem from ZilberPink.PeriodBounds.Differential
open private analytic_eval from ZilberPink.PrimeChartGraph
noncomputable section

variable {B C : ModelObj} {r n d : ℕ} {S : B.X → Mat r} {M : C.X → Mat r}
    {f : C.X → B.X}

theorem RegularMatrix.comp (hS : RegularMatrix B S) (hf : C.M.RegularInCharts B.M f) :
    RegularMatrix C (S ∘ f) :=
  fun i j => (hS i j).comp hf

variable {g : Vec d → B.X} {j : Fin B.n} {v : Vec d}

theorem Scalar.vertical {s : B.X → ℂ} (hs : Scalar B s) (hg : B.M.Plot g)
    (hj : B.M.rep (g 0) j ≠ 0) (hz : fderiv ℂ (B.M.chart j ∘ g) 0 v = 0) :
    fderiv ℂ (s ∘ g) 0 v = 0 := by
  obtain ⟨p, q, hd⟩ := hs.ratio hj
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hd
  let R := fun w => MvPolynomial.eval w p / MvPolynomial.eval w q
  let G := B.M.chart j ∘ g
  have hR : AnalyticAt ℂ R (G 0) := (analytic_eval p _).div (analytic_eval q _) (hu hx).1
  have he : s ∘ g =ᶠ[𝓝 0] R ∘ G :=
    (hg.eventually_of_near (B.M.near_of_isOpen ho hx)).mono fun _ h => (hu h).2
  have h := hR.differentiableAt.hasFDerivAt.comp 0 (hg.analytic_chart hj).differentiableAt.hasFDerivAt
  rw [(h.congr_of_eventuallyEq he).fderiv, ContinuousLinearMap.comp_apply, hz, map_zero]

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Counting horizontal and orbit directions after projection

If vertical tangent vectors act trivially on the flag, the immersed
horizontal directions contribute in addition to the Lie orbit.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Module Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B C : ModelObj} {d e n r : ℕ}

private theorem projected_rank (D : Vec d →ₗ[ℂ] Mat r) (π : Vec d →ₗ[ℂ] Vec n)
    (b : Vec e →ₗ[ℂ] Vec d) (F : Submodule ℂ (Mat r))
    (hi : Function.Injective (π.comp b)) (hb : ∀ v, D (b v) = 0)
    (hv : ∀ w, π w = 0 → D w ∈ F) :
    (e : ℤ) + Filtered.rank F D.range ≤ finrank ℂ π.range := by
  let U := F.comap D
  have hπ : π.ker ≤ U := fun w hw => hv w hw
  have hD : D.ker ≤ U := by
    intro w hw
    change D w ∈ F
    rw [LinearMap.mem_ker.mp hw]
    exact F.zero_mem
  have hU : (π.comp b).range ≤ U.map π := by
    rintro _ ⟨v, rfl⟩
    exact ⟨b v, hD (hb v), rfl⟩
  have hh := Submodule.finrank_mono hU
  rw [LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin] at hh
  have he := Filtered.map_add_kernel π U
  rw [inf_eq_right.mpr hπ] at he
  have he' := Filtered.map_add_kernel D U
  rw [inf_eq_right.mpr hD] at he'
  have hd : U.map D ≤ D.range ⊓ F := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, rfl⟩, hw⟩
  have hd' := Submodule.finrank_mono hd
  have hr := π.finrank_range_add_finrank_ker
  have hr' := D.finrank_range_add_finrank_ker
  unfold Filtered.rank
  omega

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Orbit dimensions from a projective differential system

Only the induced action on an embedded complex subsystem is compared with
the local solutions. Scalar discrepancies disappear in conjugation.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Module Matrix Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise
open private in_image from ZilberPink.PeriodBounds.Monodromy

open private compress from ZilberPink.PeriodBounds.Monodromy
noncomputable section

variable {B C : ModelObj} {d e r s m n : ℕ}

def ProjectedLocal (V : Variation B.M r) (ρ : Mat r → Mat s)
    (I : B.X → Vec m →ₗ[ℂ] Vec s) (S : B.X → Vec s →ₗ[ℂ] Vec m) (F : B.X → B.X → Mat m) : Prop :=
  ∀ x, B.M.Near x (fun y => ∀ hy : y ∈ V.patch x,
    let T := ρ (V.transition hy (V.covers y)).l
    (I y).range.map T.mulVecLin = (I x).range ∧
      ∃ a : ℂ, a ≠ 0 ∧ F x y = a • LinearMap.toMatrix' ((S x).comp (T.mulVecLin.comp (I y))))

def ProjectedVertical (V : Variation B.M r) (ρ : Mat r → Mat s)
    (I : B.X → Vec m →ₗ[ℂ] Vec s) (F : B.X → B.X → Mat m) (f : B.X → C.X) : Prop :=
  ∀ {d : ℕ} (q : Vec d → B.X), B.M.Plot q → ∀ j, C.M.rep (f (q 0)) j ≠ 0 →
    ∀ w, fderiv ℂ (C.M.chart j ∘ f ∘ q) 0 w = 0 → ∀ X : Mat r,
      (fderiv ℂ ρ 1 X).mulVecLin.comp (I (q 0)) = (I (q 0)).comp (fderiv ℂ (F (q 0) ∘ q) 0 w).mulVecLin →
        X ∈ parabolicSpace V.label (V.H (q 0) (q 0))

private theorem fixes_of_smul {L : Submodule ℂ (Mat m)} {T : Mat m} {a : ℂ}
    (ha : a ≠ 0) (h : FixesCosets L (a • T)) : FixesCosets L T := by
  intro D hD
  have h' := h D hD
  have he : (a • T) * D * (a • T)⁻¹ = T * D * T⁻¹ := by
    by_cases ht : T.det = 0
    · have he : (a • T).det = 0 := by rw [det_smul,ht,mul_zero]
      rw [nonsing_inv_apply_not_isUnit _ (by simp [he]),nonsing_inv_apply_not_isUnit _ (by simp [ht]),
        mul_zero,mul_zero]
    have hh := congrArg (fun Y => unpack (Y.mulVec (pack D))) (action_smul ht ha)
    simpa only [action,unpack_mulVec,unpack_pack] using hh
  rwa [he] at h'

variable {V : Variation B.M r} {ρ : Mat r → Mat s} {F : B.X → B.X → Mat m}
  {I : B.X → Vec m →ₗ[ℂ] Vec s} {S : B.X → Vec s →ₗ[ℂ] Vec m} {R : B.X → Submodule ℂ (Mat m)}
  {u : Fin n → B.X → ℂ} {A : B.X → Fin n → Mat m} {f : B.X → C.X} {Y : Subvariety C.X}
  {g : Vec e → B.X}

private theorem Images.lie_image (h : Images B F d R) (hF : ∀ x, F x x = 1)
    (hρ : RegularHom Set.univ ρ) (hi : ∀ x, (S x).comp (I x) = LinearMap.id)
    (hloc : ProjectedLocal V ρ I S F) {z : B.X} (hz : ∀ y, R y ≤ R z) (x : B.X)
    {X : Mat r} (hx : X ∈ lieSpace (V.rational_algebraicMonodromy x)) :
    ∃ D ∈ R z, (fderiv ℂ ρ 1 X).mulVecLin.comp (I x) = (I x).comp D.mulVecLin := by
  have hc : GradingLie.Closed (R z) := by
    obtain ⟨Q, ha, hr⟩ := h z
    have h₀ : (F z ∘ Q.g) 0 = 1 := by rw [Function.comp_apply,Q.center,hF]
    apply closed_of_log_derivative ha h₀
    · exact hr.mono fun t ht v => hz _ (in_image ht v)
    · rw [hr.self_of_nhds,h₀,Q.center,LinearMap.mulLeft_one,Submodule.map_id]
  refine image_lie_of_near V x hρ hc I S hi ?_ hx
  intro y
  obtain ⟨Q, ha, hr⟩ := h y
  have h₀ : (F y ∘ Q.g) 0 = 1 := by rw [Function.comp_apply,Q.center,hF]
  have he : B.M.Near y (fun a => FixesCosets (R z) (F y a)) :=
    Q.near_of_eventually (conjugate_sub_mem ha h₀ (hr.mono fun t ht v => hz _ (in_image ht v)) hc)
  refine ((hloc y).and he).mono ?_
  rintro t ⟨ht,hq⟩ hp
  obtain ⟨hk,a,ha,he'⟩ := ht hp
  rw [he'] at hq
  exact ⟨hk,fixes_of_smul ha hq⟩

private theorem image_rank {x : B.X} (Q : B.M.LocalPlot univ x d) {j : Fin C.n}
    (hj : C.M.rep (f (Q.g 0)) j ≠ 0) (hi : (S x).comp (I x) = LinearMap.id)
    (hv : ProjectedVertical V ρ I F f)
    (hl : ∀ X ∈ lieSpace (V.rational_algebraicMonodromy x),
      ∃ T ∈ (fderiv ℂ (F x ∘ Q.g) 0).toLinearMap.range,
        (fderiv ℂ ρ 1 X).mulVecLin.comp (I x) = (I x).comp T.mulVecLin) :
    let D := (fderiv ℂ (F x ∘ Q.g) 0).toLinearMap
    let π := (fderiv ℂ (C.M.chart j ∘ f ∘ Q.g) 0).toLinearMap
    V.monodromyOrbitRank x ≤ Filtered.rank (π.ker.map D) D.range := by
  intro D π
  let U := lieSpace (V.rational_algebraicMonodromy x)
  let P := parabolicSpace V.label (V.H x x)
  let N := π.ker.map D
  let L := (compress (LinearMap.toMatrix' (S x)) (LinearMap.toMatrix' (I x))).comp
    (fderiv ℂ ρ 1).toLinearMap
  have he (X) (hX : X ∈ U) : L X ∈ D.range ∧
      (fderiv ℂ ρ 1 X).mulVecLin.comp (I x) = (I x).comp (L X).mulVecLin := by
    obtain ⟨T,hT,h⟩ := hl X hX
    have hk : L X = T := by
      apply mulVec_injective
      funext v
      change (LinearMap.toMatrix' (S x) * fderiv ℂ ρ 1 X * LinearMap.toMatrix' (I x)).mulVec v = _
      have h' : (fderiv ℂ ρ 1 X).mulVec (I x v) = I x (T.mulVec v) := DFunLike.congr_fun h v
      rw [← mulVec_mulVec,← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,h']
      exact DFunLike.congr_fun hi _
    exact hk.symm ▸ ⟨hT,h⟩
  have hm : U.map L ≤ D.range := Submodule.map_le_iff_le_comap.mpr fun X hX => (he X hX).1
  have hk : U ⊓ N.comap L ≤ U ⊓ P := by
    rintro X ⟨hX,w,hw,heq⟩
    have hv' := hv Q.g Q.plot j hj w hw X
    rw [Q.center] at hv'
    exact ⟨hX,hv' (heq.symm ▸ (he X hX).2)⟩
  change Filtered.rank P U ≤ Filtered.rank N D.range
  refine le_trans ?_ (Filtered.rank_mono N hm)
  rw [Filtered.rank_map_of_iff L (N.comap L) N U (fun _ _ => Iff.rfl)]
  exact sub_le_sub_left (Int.ofNat_le.mpr (Submodule.finrank_mono hk)) _

private theorem dimension_of_image (hf : B.M.RegularInCharts C.M f) (hY : ∀ x, f x ∈ (Y : Set C.X))
    (hg : B.M.Plot g) (hi : Immersive g) (hp : Immersive (f ∘ g)) (hh : ∀ᶠ t in 𝓝 0, F (g 0) (g t) = 1)
    (Q : B.M.LocalPlot univ (g 0) d) (ha : AnalyticAt ℂ (F (g 0) ∘ Q.g) 0)
    (hI : (S (g 0)).comp (I (g 0)) = LinearMap.id) (hv : ProjectedVertical V ρ I F f)
    (hl : ∀ X ∈ lieSpace (V.rational_algebraicMonodromy (g 0)),
      ∃ T ∈ (fderiv ℂ (F (g 0) ∘ Q.g) 0).toLinearMap.range,
        (fderiv ℂ ρ 1 X).mulVecLin.comp (I (g 0)) = (I (g 0)).comp T.mulVecLin) :
    (e : ℤ) + V.monodromyOrbitRank (g 0) ≤ sdim Y := by
  obtain ⟨j, hj, hπ⟩ := hp
  have hj' : C.M.rep (f (Q.g 0)) j ≠ 0 := by rwa [Q.center]
  let p := C.M.chart j ∘ f ∘ Q.g
  let G := F (g 0) ∘ Q.g
  let D := (fderiv ℂ G 0).toLinearMap
  let π := (fderiv ℂ p 0).toLinearMap
  have hD := image_rank Q hj' hI hv hl
  have hq := hf.preservesPlots Q.plot
  have hy := C.M.plot_rank_le_sdim Y hq hj' (Eventually.of_forall fun t => hY (Q.g t))
  obtain ⟨b, hb0, hb, _, he⟩ := lift_plot hg hi Q
  have he' : p ∘ b =ᶠ[𝓝 0] C.M.chart j ∘ f ∘ g := he.fun_comp (C.M.chart j ∘ f)
  have hpa : DifferentiableAt ℂ p (b 0) := by rw [hb0]; exact (hq.analytic_chart hj').differentiableAt
  rw [← he'.fderiv_eq, fderiv_comp 0 hpa hb.differentiableAt, hb0] at hπ
  have hc : G ∘ b =ᶠ[𝓝 0] fun _ => 1 := (he.fun_comp (F (g 0))).trans hh
  have hga : DifferentiableAt ℂ G (b 0) := by rw [hb0]; exact ha.differentiableAt
  have hzero := ((hga.hasFDerivAt.comp 0 hb.differentiableAt.hasFDerivAt).congr_of_eventuallyEq
    hc.symm).unique (hasFDerivAt_const (1 : Mat m) (0 : Vec e))
  rw [hb0] at hzero
  refine (add_le_add_right hD _).trans ((projected_rank D π (fderiv ℂ b 0).toLinearMap
    (π.ker.map D) hπ (fun v => DFunLike.congr_fun hzero v) (fun w hw => ⟨w,hw,rfl⟩)).trans hy)

/-- Vertical tangent directions that come from the original Lie algebra must
preserve the flag. The projection then retains the full moving orbit rank. -/
theorem image_projected_dimension (h : Images B F d R) (hF : Pfaffian B F u A)
    (hρ : RegularHom Set.univ ρ) (hI : ∀ x, (S x).comp (I x) = LinearMap.id)
    (hloc : ProjectedLocal V ρ I S F)
    (hr : ∀ k, IsClosed {y | finrank ℂ (R y) ≤ k}) (hl : ∀ L, IsClosed {y | R y ≤ L})
    (hf : B.M.RegularInCharts C.M f) (hY : ∀ x, f x ∈ (Y : Set C.X))
    (hg : B.M.Plot g) (hi : Immersive g) (hp : Immersive (f ∘ g)) (hd : DenseGerm g)
    (hh : ∀ᶠ t in 𝓝 0, F (g 0) (g t) = 1) (hv : ProjectedVertical V ρ I F f) (x : B.X) :
    (e : ℤ) + V.monodromyOrbitRank x ≤ sdim Y := by
  obtain ⟨z,hz⟩ : ∃ z, ∀ y, R y ≤ R z := by
    obtain ⟨Q,ha,hq⟩ := h (g 0)
    obtain ⟨b,hb0,hb,hbi,he⟩ := lift_plot hg hi Q
    obtain ⟨z,hz,_⟩ := dense_fiber Q ha R hr hl hq hb hb0 hbi ((he.fun_comp (F (g 0))).trans hh)
      (fun D hD ht => hd D hD ((he.and ht).mono fun _ hk => hk.1 ▸ hk.2))
    exact ⟨z,hz⟩
  have hmax : ∃ᶠ s in 𝓝 0, R (g s) = R z := by
    intro hn
    have he : ∀ᶠ s in 𝓝 0, finrank ℂ (R (g s)) < finrank ℂ (R z) :=
      hn.mono fun s hs => Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hz _) hs)
    have hpos := he.self_of_nhds
    have hall := hd _ (hr (finrank ℂ (R z) - 1)) (he.mono fun _ ht => Nat.le_sub_one_of_lt ht)
    have hle : finrank ℂ (R z) ≤ finrank ℂ (R z) - 1 :=
      show z ∈ {y | finrank ℂ (R y) ≤ finrank ℂ (R z) - 1} from hall.symm ▸ mem_univ z
    omega
  obtain ⟨s, hs, hgs, his, hps, hhs⟩ := (hmax.and_eventually (hg.eventually_plot.and
    ((hi.recenter hg).and ((hp.recenter (hf.preservesPlots hg)).and (hF.recenter hg hh))))).exists
  let b := fun t => g (s + t)
  have he : R (b 0) = R z := by simpa [b] using hs
  obtain ⟨Q, ha, hq⟩ := h (b 0)
  have h0 : (F (b 0) ∘ Q.g) 0 = 1 := by
    rw [Function.comp_apply, Q.center, hF.origin]
  rw [V.monodromyOrbitRank_constant x (b 0)]
  apply dimension_of_image (g := b) hf hY hgs his hps (by simpa [b] using hhs) Q ha (hI _) hv
  rw [hq.self_of_nhds,h0,Q.center,LinearMap.mulLeft_one,Submodule.map_id,he]
  exact fun _ hX => h.lie_image hF.origin hρ hI hloc hz _ hX

end
end ZilberPink.Coordinates.HorizontalDimension
