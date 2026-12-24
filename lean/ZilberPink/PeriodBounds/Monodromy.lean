import ZilberPink.BKUCrossMonodromy
import ZilberPink.BKUJointRestriction
import ZilberPink.CompactCurve
import ZilberPink.ComparisonAdjointQuotient
import ZilberPink.HiggsGermEnd
import ZilberPink.LieDescentFlat
import ZilberPink.PeriodBounds.Differential

/-!
# Lie monodromy from local motion in a fixed Lie algebra

Suppose the loop action on a flat subspace of a representation fixes
every coset of L in its Lie normalizer. Perfectness then puts the
induced action of the monodromy Lie algebra on the subspace in L.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Matrix Set Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ}

def Normalizes (L : Submodule ℂ (Mat r)) (A : Mat r) : Prop :=
  ∀ X ∈ L, A*X - X*A ∈ L

def FixesCosets (L : Submodule ℂ (Mat r)) (T : Mat r) : Prop :=
  ∀ A, Normalizes L A → T*A*T⁻¹ - A ∈ L

variable {L : Submodule ℂ (Mat r)} {T U : Mat r}

private theorem FixesCosets.maps (h : FixesCosets L T) (hc : GradingLie.Closed L) {A : Mat r} (ha : A ∈ L) :
    T*A*T⁻¹ ∈ L := by
  simpa only [sub_add_cancel] using L.add_mem (h A (hc A ha)) ha

private theorem FixesCosets.mul (h : FixesCosets L T) (k : FixesCosets L U) (hc : GradingLie.Closed L) :
    FixesCosets L (T*U) := by
  intro A ha
  rw [Matrix.mul_inv_rev]
  have hm := L.add_mem (h.maps hc (k A ha)) (h A ha)
  simpa only [mul_sub, sub_mul, mul_assoc, sub_add_sub_cancel] using hm

private theorem FixesCosets.inv (h : FixesCosets L T) (hc : GradingLie.Closed L) (ht : IsUnit T.det) :
    FixesCosets L T⁻¹ := by
  let f := sandwich T T⁻¹
  have h₁ (A) : T⁻¹ * f A * T = A := by
    change T⁻¹ * (T * A * T⁻¹) * T = A
    rw [←mul_assoc, ←mul_assoc, nonsing_inv_mul _ ht, one_mul, mul_assoc, nonsing_inv_mul _ ht, mul_one]
  let g := f.restrict (p := L) (q := L) (fun _ ha => h.maps hc ha)
  have hi : Function.Injective g := by
    intro a b he
    apply Subtype.ext
    exact (h₁ a).symm.trans ((congrArg (fun v : L => T⁻¹ * v.val * T) he).trans (h₁ b))
  intro A ha
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hi ⟨_, h A ha⟩
  have he : f v.val = f A - A := congrArg Subtype.val hv
  have hh := h₁ v.val
  rw [he, mul_sub, sub_mul, h₁ A] at hh
  rw [nonsing_inv_nonsing_inv _ ht, ←neg_sub, hh]
  exact L.neg_mem v.property

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Derivative images of dense immersed germs -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Matrix Set Filter Module EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {d e r : ℕ} {g : Vec e → B.X}

theorem lift_plot (hg : B.M.Plot g)
    (hi : ∃ j, B.M.rep (g 0) j ≠ 0 ∧ Function.Injective (fderiv ℂ (B.M.chart j ∘ g) 0))
    (Q : B.M.LocalPlot univ (g 0) d) :
    ∃ b : Vec e → Vec d, b 0 = 0 ∧ AnalyticAt ℂ b 0 ∧
      Function.Injective (fderiv ℂ b 0) ∧ Q.g ∘ b =ᶠ[𝓝 0] g := by
  let b := Q.q ∘ B.M.chart Q.j ∘ g
  have h0 : b 0 = 0 := Q.origin
  have hb : AnalyticAt ℂ b 0 :=
    Q.analytic.comp_of_eq (hg.analytic_chart (Q.recovers.self (mem_univ _)).1) rfl
  have hc : Q.g ∘ b =ᶠ[𝓝 0] g :=
    (hg.eventually_of_near Q.recovers).mono fun s hs => (hs (mem_univ _)).2
  refine ⟨b, h0, hb, ?_, hc⟩
  obtain ⟨j, hj, hinj⟩ := hi
  let A := B.M.chart j ∘ Q.g
  have ha : DifferentiableAt ℂ A (b 0) := by
    rw [h0]
    exact (Q.plot.analytic_chart (Q.center.symm ▸ hj)).differentiableAt
  have he : A ∘ b =ᶠ[𝓝 0] B.M.chart j ∘ g := hc.fun_comp (B.M.chart j)
  rw [← he.fderiv_eq, fderiv_comp 0 ha hb.differentiableAt] at hinj
  exact fun v w h => hinj (congrArg (fderiv ℂ A (b 0)) h)

private theorem in_image {F : Vec d → Mat r} {L : Submodule ℂ (Mat r)}
    {t : Vec d} (h : (fderiv ℂ F t).toLinearMap.range = L.map (LinearMap.mulLeft ℂ (F t)))
    (v : Vec d) : (F t)⁻¹ * fderiv ℂ F t v ∈ L := by
  have hm : fderiv ℂ F t v ∈ (fderiv ℂ F t).toLinearMap.range := ⟨v, rfl⟩
  rw [h] at hm
  obtain ⟨X, hx, he⟩ := hm
  change F t * X = fderiv ℂ F t v at he
  by_cases hu : IsUnit (F t).det
  · rwa [← he, ← mul_assoc, nonsing_inv_mul _ hu, one_mul]
  · rw [nonsing_inv_apply_not_isUnit _ hu, zero_mul]
    exact L.zero_mem

/-- Every Zariski-closed set containing the germ contains the whole source. -/
def DenseGerm (g : Vec e → B.X) : Prop :=
  ∀ S : Set B.X, IsClosed S → (∀ᶠ t in 𝓝 0, g t ∈ S) → S = univ

end
end ZilberPink.Coordinates.HorizontalDimension

/-! Monodromy orbit rank under a change of smooth presentation. -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set
noncomputable section

variable {B C : ModelObj} {r : ℕ} (V : Variation B.M r) {f : C.X → B.X}

theorem orbitRank_eq_of_piece (hf : C.M.RegularInCharts B.M f) {Y : Subvariety B.X}
    (hy : closure (range f) = (Y : Set B.X)) (P : SmoothPiece B Y) (x : C.X) (y : P.B.X) :
    (V.pullback hf).monodromyOrbitRank x = (V.pullback P.regular).monodromyOrbitRank y :=
  le_antisymm (V.monodromyOrbitRank_le_of_dense_preimage P.regular hf (P.dense_above hf hy) y x)
    (V.monodromyOrbitRank_le_of_dense_preimage hf P.regular (P.dense_preimage hy) x y)

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Lie monodromy on an embedded complex local system

The restricted representation need not be rational. We use perfectness
before restriction, on the monodromy Lie algebra of the original variation.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Matrix Set Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise

open private RegularHom.mem_lie_iff_arc from ZilberPink.ARSurjective
noncomputable section

variable {r s m : ℕ} {ρ : Mat r → Mat s} {S : Set (Mat r)}

private theorem regular_image_closure (hS : ∀ T ∈ S, T.det ≠ 0)
    (hρ : ∀ i j, FrameRegular (fun T => ρ T i j)) {X : Mat r} (hx : X ∈ frameClosure S) :
    ρ X ∈ MatrixWords.affine (ρ '' S) := by
  intro p hp
  exact (FrameRegular.eval_polynomial (fun ij : Fin s × Fin s => hρ ij.1 ij.2) p).zero_of_mem_closure hS
    (fun _ ht => hp _ (mem_image_of_mem _ ht)) hx

private theorem differential_mem (hS : ∀ T ∈ S, T.det ≠ 0)
    (hρ : ∀ i j, FrameRegular (fun T => ρ T i j)) (U : Submodule ℂ (Mat s))
    (h : ∀ T ∈ S, ρ T ∈ U) {X} (hx : X ∈ lie (frameClosure S)) : fderiv ℂ ρ 1 X ∈ U := by
  have ha : AnalyticAt ℂ ρ 1 := analyticAt_pi_iff.mpr fun i =>
    analyticAt_pi_iff.mpr fun j => (hρ i j).analyticAt (by simp)
  obtain ⟨f,h₀,hf,_,hd⟩ := (RegularHom.mem_lie_iff_arc X).mp hx
  have hu : Submodule.span ℂ (ρ '' S) ≤ U := Submodule.span_le.mpr (image_subset_iff.mpr h)
  have he := hf.mono fun t ht => hu (MatrixWords.affine_mem_span (regular_image_closure hS hρ ht))
  have hg := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  apply U.closed_of_finiteDimensional.mem_of_tendsto hg.tendsto_slope
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  rw [slope_def_module]
  exact U.smul_mem _ (U.sub_mem ht he.self_of_nhds)

private def readBracket (A : Mat r) : Mat (r*r) →ₗ[ℂ] Mat r where
  toFun D := unpack (D.mulVec (pack A)) - unpack (D.mulVec (pack 1)) * A
  map_add' X Y := by
    have h (v w) := (unpackEquiv r).map_add v w
    change ∀ v w, unpack (v + w) = unpack v + unpack w at h
    simp only [add_mulVec,h,add_mul,add_sub_add_comm]
  map_smul' c X := by
    have h (v) := (unpackEquiv r).map_smul c v
    change ∀ v, unpack (c • v) = c • unpack v at h
    simp only [smul_mulVec,h,smul_mul_assoc,smul_sub,RingHom.id_apply]

private theorem bracket_of_conjugates (hS : ∀ T ∈ S, T.det ≠ 0)
    (U : Submodule ℂ (Mat r)) (A : Mat r) (h : ∀ T ∈ S, T*A*T⁻¹ - A ∈ U)
    {X} (hx : X ∈ lie (frameClosure S)) : X*A - A*X ∈ U := by
  have hρ (u v : Fin (r*r)) : FrameRegular (fun T : Mat r => action T u v) := by
    obtain ⟨i,j,rfl⟩ := exists_index u
    obtain ⟨k,l,rfl⟩ := exists_index v
    simp only [action_index]
    exact (FrameRegular.entry i k).mul (FrameRegular.inv_entry l j)
  have hd : ∀ T ∈ S, action T ∈ U.comap (readBracket A) := by
    intro T ht
    change unpack ((action T).mulVec _) - unpack ((action T).mulVec _) * A ∈ U
    simpa only [action,unpack_mulVec,unpack_pack,mul_one,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hS T ht)),
      one_mul] using h T ht
  have hh := differential_mem hS hρ _ hd hx
  rw [fderiv_action_apply] at hh
  change unpack ((ad X).mulVec _) - unpack ((ad X).mulVec _) * A ∈ U at hh
  simpa only [ad_mulVec_pack,unpack_pack,one_mul,mul_one,sub_self,zero_mul,sub_zero] using hh

private abbrev Rect (s m : ℕ) := Matrix (Fin s) (Fin m) ℂ

private def compress (R : Rect m s) (I : Rect s m) : Mat s →ₗ[ℂ] Mat m where
  toFun T := R * T * I
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

private def respects (R : Rect m s) (I : Rect s m) : Submodule ℂ (Mat s) where
  carrier := {T | T * I = I * compress R I T}
  zero_mem' := by simp
  add_mem' := by
    intro T U h k
    simp only [mem_setOf_eq,Matrix.add_mul,map_add,Matrix.mul_add] at *
    rw [h,k]
  smul_mem' := by
    intro c T h
    simp only [mem_setOf_eq,Matrix.smul_mul,map_smul,Matrix.mul_smul] at *
    rw [h]

variable {L : Submodule ℂ (Mat m)} {T U : Mat s} {I J K : Rect s m} {R : Rect m s}

private def Induced (L : Submodule ℂ (Mat m)) (T : Mat s) (I J : Rect s m) : Prop :=
  ∃ A : Mat m, T * I = J * A ∧ IsUnit A.det ∧ FixesCosets L A

private theorem Induced.mul (h : Induced L T J K) (k : Induced L U I J) (hc : GradingLie.Closed L) :
    Induced L (T*U) I K := by
  obtain ⟨A,hA,ha,h⟩ := h
  obtain ⟨B,hB,hb,k⟩ := k
  refine ⟨A*B,?_,by rw [det_mul]; exact ha.mul hb,FixesCosets.mul h k hc⟩
  rw [Matrix.mul_assoc,hB,← Matrix.mul_assoc,hA,Matrix.mul_assoc]

private theorem reverse_eq {A : Mat m} (h : T * I = J * A) (ht : IsUnit T.det) (ha : IsUnit A.det) :
    T⁻¹ * J = I * A⁻¹ := by
  calc
    _ = T⁻¹ * (J * A) * A⁻¹ := by simp only [Matrix.mul_assoc,mul_nonsing_inv _ ha,Matrix.mul_one]
    _ = _ := by rw [← h,← Matrix.mul_assoc,nonsing_inv_mul _ ht,Matrix.one_mul]

private theorem Induced.inv (h : Induced L T I J) (hc : GradingLie.Closed L) (ht : IsUnit T.det) :
    Induced L T⁻¹ J I := by
  obtain ⟨A,hA,ha,h⟩ := h
  exact ⟨A⁻¹,reverse_eq hA ht ha,isUnit_nonsing_inv_det _ ha,FixesCosets.inv h hc ha⟩

private theorem Induced.at_loop (h : Induced L T I I) (hi : R * I = 1) :
    T ∈ respects R I ∧ IsUnit (compress R I T).det ∧ FixesCosets L (compress R I T) := by
  obtain ⟨A,hA,ha,h⟩ := h
  have he : compress R I T = A := by
    change R * T * I = _
    rw [Matrix.mul_assoc,hA,← Matrix.mul_assoc,hi,Matrix.one_mul]
  change T * I = I * compress R I T ∧ _
  rw [he]
  exact ⟨hA,ha,h⟩

private theorem compress_conj (h : Induced L T I I) (ht : IsUnit T.det) (hi : R * I = 1)
    (hu : U ∈ respects R I) (hn : Normalizes L (compress R I U)) :
    compress R I (T*U*T⁻¹ - U) ∈ L := by
  let Q := compress R I
  obtain ⟨hk,ha,hf⟩ := h.at_loop hi
  have he : Q (T*U*T⁻¹) = Q T * Q U * (Q T)⁻¹ := by
    have hm := reverse_eq (show T * I = I * Q T from hk) ht ha
    change R * (T * U * T⁻¹) * I = _
    rw [Matrix.mul_assoc,Matrix.mul_assoc,hm,← Matrix.mul_assoc (T*U),Matrix.mul_assoc T U I,
      show U * I = I * Q U from hu]
    change _ = R * T * I * Q U * (Q T)⁻¹
    simp only [Matrix.mul_assoc]
  change Q _ ∈ L
  rw [map_sub,he]
  exact hf _ hn

private theorem restricted_lie (hG : RationalGroup (frameClosure S))
    (hp : derivedSpan (frameClosure S) = lieSpace hG) (hρ : RegularHom (frameClosure S) ρ)
    (hS : ∀ T ∈ S, T ∈ frameClosure S) (hi : R * I = 1) (hc : GradingLie.Closed L)
    (h : ∀ T ∈ S, Induced L (ρ T) I I) {X} (hx : X ∈ lieSpace hG) :
    ∃ A ∈ L, fderiv ℂ ρ 1 X * I = I * A := by
  let D := (fderiv ℂ ρ 1).toLinearMap
  let Q := compress R I
  have hn (T) (ht : T ∈ S) : T.det ≠ 0 := (hS T ht).1
  have hm (T) (ht : T ∈ S) : (ρ T).det ≠ 0 := hρ.det_ne hG (hS T ht)
  have hm' : ∀ Y ∈ ρ '' S, Y.det ≠ 0 := by rintro _ ⟨T,ht,rfl⟩; exact hm T ht
  have hud : MapsTo ρ (frameClosure S) (frameClosure (ρ '' S)) :=
    fun _ ht => ⟨hρ.det_ne hG ht,regular_image_closure hn hρ.regular ht⟩
  have hd {Y} (hy : Y ∈ lieSpace hG) : D Y ∈ respects R I :=
    differential_mem hn hρ.regular _ (fun T ht => ((h T ht).at_loop hi).1) hy
  have hb {Y} (hy : Y ∈ lieSpace hG) : Normalizes L (Q (D Y)) := by
    intro A hA
    let V := I * A * R
    have hv : V * I = I * A := by simp only [V,Matrix.mul_assoc,hi,Matrix.mul_one]
    have he : Q V = A := by
      change R * V * I = A
      rw [Matrix.mul_assoc,hv,← Matrix.mul_assoc,hi,Matrix.one_mul]
    have hv' : V ∈ respects R I := show V * I = I * Q V by rw [he,hv]
    have ht : ∀ T ∈ ρ '' S, T*V*T⁻¹ - V ∈ L.comap Q := by
      rintro _ ⟨T,ht,rfl⟩
      exact compress_conj (h T ht) (isUnit_iff_ne_zero.mpr (hm T ht)) hi hv' (he.symm ▸ hc A hA)
    have hw := bracket_of_conjugates hm' _ V ht (hρ.maps_lie_of_mapsTo hud hy)
    change Q (D Y * V - V * D Y) ∈ L at hw
    rw [map_sub] at hw
    have hh (P H : Mat s) (hH : H ∈ respects R I) : Q (P*H) = Q P * Q H := by
      change R * (P*H) * I = R * P * I * Q H
      simp only [Matrix.mul_assoc,show H*I=I*Q H from hH]
    rwa [hh _ _ hv',hh _ _ (hd hy),he] at hw
  refine ⟨Q (D X),?_,hd hx⟩
  have hh : lieSpace hG ≤ L.comap (Q.comp D) := by
    rw [←hp]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Y,hY,Z,hZ,rfl⟩
    refine bracket_of_conjugates hn _ Z ?_ hY
    intro T ht
    change Q (D (T*Z*T⁻¹ - Z)) ∈ L
    have he : D (T*Z*T⁻¹) = ρ T * D Z * (ρ T)⁻¹ :=
      (hρ.conjugate_derivative hG (hS T ht) hZ).2
    rw [map_sub D,he]
    exact compress_conj (h T ht) (isUnit_iff_ne_zero.mpr (hm T ht)) hi (hd hZ) (hb hZ)
  exact hh hx

private theorem retraction_matrix {j : Vec m →ₗ[ℂ] Vec s} {p : Vec s →ₗ[ℂ] Vec m}
    (hj : p.comp j = LinearMap.id) : LinearMap.toMatrix' p * LinearMap.toMatrix' j = 1 := by
  rw [← LinearMap.toMatrix'_comp,hj,LinearMap.toMatrix'_id]

private theorem induced_of_map (ht : IsUnit T.det)
    {i j : Vec m →ₗ[ℂ] Vec s} {p q : Vec s →ₗ[ℂ] Vec m}
    (hi : p.comp i = LinearMap.id) (hj : q.comp j = LinearMap.id)
    (h : i.range.map T.mulVecLin ≤ j.range)
    (hc : FixesCosets L (LinearMap.toMatrix' (q.comp (T.mulVecLin.comp i)))) :
    Induced L T (LinearMap.toMatrix' i) (LinearMap.toMatrix' j) := by
  let A := LinearMap.toMatrix' (q.comp (T.mulVecLin.comp i))
  have he : T * LinearMap.toMatrix' i = LinearMap.toMatrix' j * A := by
    apply mulVec_injective
    funext v
    obtain ⟨w,hw⟩ := h (show T.mulVec (i v) ∈ _ from ⟨i v,⟨v,rfl⟩,rfl⟩)
    have hh : q (j w) = w := DFunLike.congr_fun hj w
    simp only [← mulVec_mulVec,A,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,mulVecLin_apply,← hw,hh]
  refine ⟨A,he,?_,hc⟩
  have hh : (LinearMap.toMatrix' p * T⁻¹ * LinearMap.toMatrix' j) * A = 1 := by
    rw [Matrix.mul_assoc,← he,Matrix.mul_assoc,← Matrix.mul_assoc T⁻¹,nonsing_inv_mul _ ht,Matrix.one_mul,
      retraction_matrix hi]
  apply isUnit_iff_ne_zero.mpr
  intro ha
  have hd := congrArg Matrix.det hh
  rw [det_mul,ha,mul_zero,det_one] at hd
  exact zero_ne_one hd

variable {B : ModelObj} (V : Variation B.M r) (x : B.X)
    (hρ : RegularHom Set.univ ρ) (hc : GradingLie.Closed L)

private theorem image_unit (hρ : RegularHom Set.univ ρ) (e : RationalChange r) : IsUnit (ρ e.l).det := by
  have he : ρ e.l * ρ e.v = 1 := by rw [← hρ.mul _ (mem_univ _) _ (mem_univ _),e.lv,hρ.one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul
    (show (ρ e.l).det * (ρ e.v).det ≠ 0 by rw [← det_mul,he,det_one]; exact one_ne_zero))

include hρ hc in
private theorem induced_loop (J : B.X → Rect s m)
    (h : ∀ y, B.M.Near y (fun z => ∀ hz : z ∈ V.patch y,
      Induced L (ρ (V.transition hz (V.covers z)).l) (J z) (J y)))
    (γ : Path (B.M.point x) (B.M.point x)) :
    Induced L (ρ (V.transportChange γ).l) (J x) (J x) := by
  let a := fun t : unitInterval => B.M.value (γ t)
  let K := fun t => ρ (V.transportAlong γ t).l
  have hk : IsLocallyConstant (fun t => Induced L (K t) (J x) (J (a t))) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    have ht : ∀ᶠ u in 𝓝 t, ∀ hz : a u ∈ V.patch (a t),
        Induced L (ρ (V.transition hz (V.covers _)).l) (J (a u)) (J (a t)) :=
      γ.continuous.continuousAt.eventually
        ((B.M.eventually_point_iff (a t) (fun z => ∀ hz : B.M.value z ∈ V.patch (a t),
          Induced L (ρ (V.transition hz (V.covers _)).l) (J (B.M.value z)) (J (a t)))).mpr (h _))
    filter_upwards [V.transportAlong_near γ t,ht] with u htu hr
    obtain ⟨hv,hh⟩ := htu
    let e := V.transition hv (V.covers _)
    change e * V.transportAlong γ u = V.transportAlong γ t at hh
    have he : ρ e.l * K u = K t := by
      dsimp only [K]
      rw [← hρ.mul _ (mem_univ _) _ (mem_univ _),← RationalChange.mul_l,hh]
    have hf : (ρ e.l)⁻¹ * K t = K u := by
      rw [← he,← mul_assoc,nonsing_inv_mul _ (image_unit hρ e),one_mul]
    have hp : Induced L (ρ e.l) (J (a u)) (J (a t)) := hr hv
    exact propext ⟨fun h => he ▸ hp.mul h hc,fun h => hf ▸ (hp.inv hc (image_unit hρ e)).mul h hc⟩
  have hi : RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ)) = 1 := by
    apply RationalChange.eq_of_left_eq
    simp [RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have he : Induced L (ρ (V.transportChange γ).l) (J x) (J x) = Induced L 1 (J x) (J x) := by
    simpa only [K,a,Path.source,Path.target,ProjectiveModel.value_point,Variation.transportAlong_one,
      Variation.transportAlong_zero,hi,RationalChange.one_l,hρ.one] using hk.apply_eq_of_preconnectedSpace 1 0
  exact he.mpr ⟨1,by simp,by simp,fun _ _ => by simp⟩

/-- In any complex embedded subsystem with left inverses, local preservation
of the cosets of a Lie algebra forces the induced Lie monodromy into it.
Both the embedding and the retraction may vary with the base point. -/
theorem image_lie_of_near (hρ : RegularHom Set.univ ρ) (hc : GradingLie.Closed L)
    (I : B.X → Vec m →ₗ[ℂ] Vec s) (R : B.X → Vec s →ₗ[ℂ] Vec m)
    (hi : ∀ y, (R y).comp (I y) = LinearMap.id)
    (h : ∀ y, B.M.Near y (fun z => ∀ hz : z ∈ V.patch y,
      let T := ρ (V.transition hz (V.covers z)).l
      (I z).range.map T.mulVecLin = (I y).range ∧
        FixesCosets L (LinearMap.toMatrix' ((R y).comp (T.mulVecLin.comp (I z))))))
    {X : Mat r} (hx : X ∈ lieSpace (V.rational_algebraicMonodromy x)) :
    ∃ A ∈ L, (fderiv ℂ ρ 1 X).mulVecLin.comp (I x) = (I x).comp A.mulVecLin := by
  let J := fun y => LinearMap.toMatrix' (I y)
  let S := RationalChange.l '' (V.monodromyGroup x : Set (RationalChange r))
  have hs : ∀ T ∈ S, T ∈ frameClosure S := by
    rintro _ ⟨e,he,rfl⟩
    exact mem_matrixClosure _ he
  have hl : ∀ T ∈ S, Induced L (ρ T) (J x) (J x) := by
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    apply induced_loop V x hρ hc J _ γ
    intro y
    exact (h y).mono fun z ht hz => induced_of_map (image_unit hρ _) (hi z) (hi y) (ht hz).1.le (ht hz).2
  have hr : RegularHom (frameClosure S) ρ :=
    ⟨hρ.regular,hρ.one,fun A _ B _ => hρ.mul A (mem_univ _) B (mem_univ _),fun σ A _ => hρ.map σ A (mem_univ _)⟩
  have hp := V.algebraicMonodromy_perfect B.smooth x (B.M.fixedPart B.smooth)
  obtain ⟨A,hA,he⟩ := restricted_lie (V.rational_algebraicMonodromy x) hp hr hs (retraction_matrix (hi x)) hc hl hx
  refine ⟨A,hA,LinearMap.ext fun v => ?_⟩
  simpa only [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,mulVecLin_apply]
    using congrArg (fun T => T.mulVec v) he

end
end ZilberPink.Coordinates.HorizontalDimension
