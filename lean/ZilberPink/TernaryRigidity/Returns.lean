import ZilberPink.MOChange
import ZilberPink.PartialTransport
import ZilberPink.PermutedDerivTransfer
import ZilberPink.PermutedSpinNeutral
import ZilberPink.SpinJetActive
import ZilberPink.SpinRotateScalar
import ZilberPink.TernaryRigidity.Monodromy
import ZilberPink.TraceCorrespondence.Isotropic

/-!
# Returning to the prescribed summand

Extend the match between transported summands by zero. Its continuation
uses no inverse on the ambient system.
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter PathCover RiemannCover Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {R : Mat 3} {f : ℂ → ℂ}
variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {H : Mat 3} {S : RationalChange 3}

theorem match_scalar {v : ℂ → Vec 3} {u : ℂ} (h : MovingRay a Q H v u)
    (he : ∀ᶠ t in 𝓝 u, rayMatch v S.l t (f t))
    (hr : ∀ᶠ t in 𝓝 u, rayMatch v R t (f t)) :
    ∃ c : ℂ, R = c • S.l := by
  have h₀ : ∀ᶠ t in 𝓝 u, rayMatch v (S.v*R) t t := by
    filter_upwards [h.analytic.continuousAt.eventually_ne h.nonzero, he, hr] with t ht he hr
    exact (he.reverse ht).mul hr
  obtain ⟨c, hc⟩ := scalar_of_ray h.polarized h.shape h.analytic h.nonzero h.highest h.moving h.null h₀
  refine ⟨c, ?_⟩
  simpa only [←mul_assoc, S.lv, one_mul, mul_smul_comm, mul_one] using congrArg (S.l * ·) hc

end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Paired returns on a ternary block

The map on the ambient system is zero on the other blocks. Continuation
of the filtration equations uses no inverse of this partial map
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Set Filter PathCover RiemannCover Infinitesimal AffineLine PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ}

private def entry (R : Mat r) (i j : Fin r) (G H : Mat r) := (H * R * G.adjugate) i j

private theorem analytic_entry (R : Mat r) (i j : Fin r) {z : ℂ} {G H : ℂ → Mat r}
    (hg : AnalyticAt ℂ G z) (hh : AnalyticAt ℂ H z) :
    AnalyticAt ℂ (fun t => entry R i j (G t) (H t)) z := by
  have had (u v : Fin r) : AnalyticAt ℂ (fun t => (G t).adjugate u v) z := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
    refine Finset.analyticAt_fun_prod _ fun p _ => ?_
    simp_rw [Matrix.updateRow_apply]
    split
    · exact analyticAt_const
    exact LogDegree.analytic_entry hg _ _
  simp only [entry, Matrix.mul_apply]
  refine Finset.analyticAt_fun_sum _ fun k _ => AnalyticAt.mul ?_ (had k j)
  exact Finset.analyticAt_fun_sum _ fun u _ => (LogDegree.analytic_entry hh i u).mul analyticAt_const

private theorem entry_iff {R G H : Mat r} {i j : Fin r} (hg : G.det ≠ 0) :
    entry R i j G H = 0 ↔ (H*R*G⁻¹) i j = 0 := by
  have h : G.adjugate = G.det • G⁻¹ := by
    rw [←one_mul G⁻¹,←smul_mul_assoc,←adjugate_mul, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg), mul_one]
  rw [entry, h, mul_smul_comm]
  exact mul_eq_zero_iff_left hg

variable {P : Finset ℂ} {W : Variation (model P) r} {A F : ℂ → Mat r} {x y : punctured P}
    {i : Space P} {q : PlaneBranch.Poly} {f : ℂ → ℂ}

/-- Continue any family of zero entries of a comparison in fundamental frames. -/
theorem bridge_return (ha : AnalyticOnNhd ℂ A (punctured P))
    (hx : ∀ᶠ t in 𝓝 x.val, LinearAt A F t ∧ (F t).det ≠ 0)
    (hy : ∀ᶠ t in 𝓝 y.val, LinearAt A F t ∧ (F t).det ≠ 0)
    (hf : PlaneBranch.Branch q x.val y.val f) (R : Mat r) (B : Fin r → Fin r → Prop)
    (hm : ∀ᶠ t in 𝓝 x.val, ∀ i j, B i j → bridge F R t (f t) i j = 0)
    (γ : Path x x) (δ : Path y y)
    (hpath : ∀ s, MvPolynomial.eval ![(γ s).val,(δ s).val] q = 0 ∧
      MvPolynomial.eval ![(γ s).val,(δ s).val] (MvPolynomial.pderiv 1 q) ≠ 0)
    (hu : (returnMatrix A γ (F x.val)).det ≠ 0) :
    ∀ᶠ t in 𝓝 x.val, ∀ i j, B i j →
      bridge F (returnMatrix A δ (F y.val)*R*(returnMatrix A γ (F x.val))⁻¹) t (f t) i j = 0 := by
  obtain ⟨L, hL, hn⟩ := PlaneBranch.continuation (continuous_subtype_val.comp γ.continuous)
    (continuous_subtype_val.comp δ.continuous) (fun r => (hpath r).1) (fun r => (hpath r).2)
  have h₀ : PlaneBranch.Branch q x.val y.val (L 0) := by simpa only [Function.comp_apply, Path.source] using hL 0
  have h₁ : PlaneBranch.Branch q x.val y.val (L 1) := by simpa only [Function.comp_apply, Path.target] using hL 1
  have hs := (hpath 0).2
  rw [Path.source, Path.source] at hs
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : B i j
  swap
  · exact .of_forall fun _ h => (hij h).elim
  have hg : ∀ᶠ t in 𝓝 x.val, entry R i j (F t) (F (L 0 t)) = 0 := by
    filter_upwards [hm, h₀.unique hf hs, hx] with t ht he hv
    rw [he, entry_iff hv.2]
    exact ht i j hij
  have hp := paired_return (f := entry R i j) (fun h k => analytic_entry R i j h k)
    ha ha γ δ L (fun s => ⟨(hL s).analytic,(hL s).value, hn s⟩)
    (hx.mono fun _ h => h.1) (hy.mono fun _ h => h.1) hx.self_of_nhds.2 hy.self_of_nhds.2 hg
  filter_upwards [hp, h₁.unique hf hs, hx] with t ht he hv _
  rw [he, entry_iff (by rw [det_mul]; exact mul_ne_zero hv.2 hu), Matrix.mul_inv_rev] at ht
  simpa only [bridge, mul_assoc] using ht

structure FramedAt (W : Variation (model P) r) (i : Space P) (A F : ℂ → Mat r) (t : ℂ) : Prop where
  site : AtSite W i F t
  linear : LinearAt A F t
  det : (F t).det ≠ 0

theorem FramedAt.filtered {s t : ℂ} (ht : FramedAt W i A F t) (hs : FramedAt W i A F s) (T : Mat r) :
    FilteredLine.upper W.label (bridge F T t s) ↔
      ∀ p, MapsTo T.mulVec (step W.label (W.H i (line P t)) p) (step W.label (W.H i (line P s)) p) := by
  rw [bridge_filtered _ hs.det]
  simp only [ht.site.2.2, hs.site.2.2]

namespace Block

theorem project_extend (L : Block r) (T S : Mat r) (R : Mat 3) :
    L.proj.l (T * L.extend R * S) = L.proj.l T * R * L.proj.l S := by
  simp only [MTQuotient.l_apply, extend, Matrix.mul_assoc]

variable {L : Block r} {a : Fin 3 → ℤ} {H : ℂ → Mat 3} {v : ℂ → Vec 3} {R : RationalChange 3}
  (ha : AnalyticOnNhd ℂ A (punctured P))
  (hx : ∀ᶠ t in 𝓝 x.val, L.Good W i a H v t ∧ FramedAt W i A F t)
  (hy : ∀ᶠ t in 𝓝 y.val, L.Good W i a H v t ∧ FramedAt W i A F t)
  (hf : PlaneBranch.Branch q x.val y.val f) (hR : Isom L.Q R)
  (hm : ∀ᶠ t in 𝓝 x.val, rayMatch v R.l t (f t))
  (γ : Path x x) (δ : Path y y)
  (hpath : ∀ s, MvPolynomial.eval ![(γ s).val,(δ s).val] q = 0 ∧
    MvPolynomial.eval ![(γ s).val,(δ s).val] (MvPolynomial.pderiv 1 q) ≠ 0)
  (hu : (returnMatrix A γ (F x.val)).det ≠ 0)

include ha hx hy hf hR hm hpath hu in
theorem scalar_return :
    ∃ c : ℂ, L.proj.l (returnMatrix A δ (F y.val)) * R.l * L.proj.l ((returnMatrix A γ (F x.val))⁻¹) =
      c • R.l := by
  have hft : Tendsto f (𝓝 x.val) (𝓝 y.val) := hf.value ▸ hf.analytic.continuousAt.tendsto
  have hh : ∀ᶠ t in 𝓝 x.val, FilteredLine.upper W.label (bridge F (L.extend R.l) t (f t)) := by
    filter_upwards [hx, hft.eventually hy, hm] with t ht hs hm
    apply (ht.2.filtered hs.2 _).mpr
    exact (ht.1.match_tori hs.1 hR hm).maps_step (W.polarized _ _ ht.1.2.1).basis (W.polarized _ _ hs.1.2.1).basis
  have hp := bridge_return ha (hx.mono fun _ h => ⟨h.2.linear, h.2.det⟩)
    (hy.mono fun _ h => ⟨h.2.linear, h.2.det⟩) hf _ (fun i j => W.label i < W.label j) hh γ δ hpath hu
  rw [←project_extend]
  apply match_scalar hx.self_of_nhds.1.2.2.2 hm
  filter_upwards [hx, hft.eventually hy, hp] with t ht hs he
  exact ht.1.restricts hs.1 ((ht.2.filtered hs.2 _).mp he 1)

include ha hx hy hf hR hm hpath hu in
theorem projective_return (hS : L.proj.Respects (returnMatrix A γ (F x.val))) :
    ∃ c : ℂ, L.proj.l (returnMatrix A δ (F y.val)) * R.l =
      c • (R.l * L.proj.l (returnMatrix A γ (F x.val))) := by
  let S := returnMatrix A γ (F x.val)
  have hinv : L.proj.l S⁻¹ * L.proj.l S = 1 := by
    apply mul_eq_one_comm.mp
    rw [←L.proj.l_mul hS, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu), L.proj.l_one]
  obtain ⟨c, hc⟩ := scalar_return ha hx hy hf hR hm γ δ hpath hu
  refine ⟨c, ?_⟩
  simpa only [S, mul_assoc, hinv, mul_one, smul_mul_assoc] using congrArg (· * L.proj.l S) hc

end Block
end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Block returns in the fixed base marking

Both connectors identify the local block with the same marked block
by the same ternary isometry. Only the source loop must preserve the
kernel of the projection to cancel its inverse
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Filter PathCover RiemannCover Infinitesimal AffineLine PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {x y b : punctured P} {A : ℂ → Mat r}
  (V : Variation (model P) r) {i : Space P}

theorem line_val (x : punctured P) : line P x.val = mark x := line_coord (mark x)

def transB (p : Path x b) := V.transportChange (p.map (classicalLine P).continuous)

theorem transB_comp (p : Path x y) (k : Path y b) :
    transB V (p.trans k) = transB V k * transB V p := by
  rw [transB, Path.map_trans, V.transportChange_trans_mul]
  rfl

theorem transB_rev (p : Path x y) : transB V p.symm = (transB V p)⁻¹ := by
  rw [transB,←Path.map_symm, V.transportChange_symm]
  rfl

theorem transB_hom {s t : Path x b} (he : Path.Homotopic.Quotient.mk s = Path.Homotopic.Quotient.mk t) :
    transB V s = transB V t :=
  V.transportChange_homotopic ((Path.Homotopic.Quotient.eq.mp he).map ⟨_,(classicalLine P).continuous⟩)

def binding (p : Path x b) (h : mark x ∈ V.patch i) :=
  transB V p * V.transition (V.covers (mark x)) h

theorem binding_eq (p : Path x b) (q : Path y b) (s : Path x y)
    (hx : mark x ∈ V.patch i) (hy : mark y ∈ V.patch i) (h : ∀ t, mark (s t) ∈ V.patch i)
    (hp : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk (s.trans q)) :
    binding V p hx = binding V q hy := by
  have hs : transB V s = V.transition (V.covers (mark y)) hy * V.transition hx (V.covers (mark x)) :=
    V.transportChange_in (s.map (classicalLine P).continuous) h hx hy
  simp only [binding, transB_hom V hp, transB_comp, hs, mul_assoc, V.transition_mul, V.transition_self, mul_one]

variable {V} {C : Realization V A}

theorem agrees_patch (h : Agrees C i x.val) : mark x ∈ V.patch i := by
  simpa only [line_val] using h.choose

theorem return_binding (h : Agrees C i x.val) (p : Path x b) (γ : Path x x) :
    (binding V p (agrees_patch h)).act (returnMatrix A γ (C.C i x.val)) =
      V.loopMatrices (classicalLine P) b (changeLoops p (.fromPath (.mk γ))) := by
  let D := V.transition (V.covers (mark x)) (agrees_patch h)
  have he : C.C i x.val = C.C (mark x) x.val * D.l := by
    have hq : (V.transition (agrees_patch h) (V.covers _))⁻¹ = D := by
      apply inv_eq_of_mul_eq_one_left
      simp only [D, V.transition_mul, V.transition_self]
    simpa only [line_val,←RationalChange.inv_l, hq] using h.choose_spec
  have ht := returnMatrix_mul (γ := γ) (fun t => C.analytic_connection (γ t).property)
    (C.C (mark x) x.val) D.l D.det_left_ne_zero
  have hr : returnMatrix A γ (C.C (mark x) x.val) = (transB V γ).l := C.returnMatrix_eq_betti γ
  change (transB V p * D).act _ = (transB V (p.symm.trans (γ.trans p))).l
  rw [transB_comp, transB_comp, transB_rev, he, ht, hr, Matrix.inv_eq_left_inv D.vl]
  simp only [RationalChange.act,←RationalChange.inv_l,←RationalChange.mul_l,
    _root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left]

theorem framedAt_near (hd : FlatForm.Adapted C (fun _ => 1)) (i : Space P) :
    ∀ᶠ t in 𝓝 (coord i), FramedAt V i A (C.C i) t ∧ Agrees C i t := by
  filter_upwards [(isOpen_punctured P).eventually_mem (coord_notMem i),
    hd.flat_steps i, C.equation_near i, agrees_near C i] with t ht hs hh hg
  exact ⟨⟨⟨ht, hs.1, by simpa only [FlatForm.flat, mul_one] using hs.2⟩, hh.2, hh.1⟩, hg⟩

namespace Block

variable {L B : Block r} {a : Fin 3 → ℤ} {H : ℂ → Mat 3} {v : ℂ → Vec 3}
  {R e : RationalChange 3} {f : ℂ → ℂ} {q : PlaneBranch.Poly}

theorem paired_binding (hx : ∀ᶠ z in 𝓝 x.val, L.Good V i a H v z ∧ FramedAt V i A (C.C i) z)
    (hy : ∀ᶠ z in 𝓝 y.val, L.Good V i a H v z ∧ FramedAt V i A (C.C i) z)
    (h₁ : Agrees C i x.val) (h₂ : Agrees C i y.val) (p : Path x b) (t : Path y b)
    (hp : L.Identifies B (binding V p (agrees_patch h₁)) e)
    (ht : L.Identifies B (binding V t (agrees_patch h₂)) e)
    (hf : PlaneBranch.Branch q x.val y.val f) (hR : Isom L.Q R)
    (hm : ∀ᶠ z in 𝓝 x.val, rayMatch v R.l z (f z))
    {g : Loops x} {w : Loops y} (hw : Paired q g w)
    (hs : B.proj.Respects (V.loopMatrices (classicalLine P) b (changeLoops p g))) :
    ∃ c : ℂ, B.proj.l (V.loopMatrices (classicalLine P) b (changeLoops t w)) * e.act R.l =
      c • (e.act R.l * B.proj.l (V.loopMatrices (classicalLine P) b (changeLoops p g))) := by
  obtain ⟨γ, δ, rfl, rfl, hh⟩ := hw
  let S := returnMatrix A γ (C.C i x.val)
  let U := V.loopMatrices (classicalLine P) b (changeLoops p (.fromPath (.mk γ)))
  have hU : U.det ≠ 0 := (transB V (p.symm.trans (γ.trans p))).det_left_ne_zero
  have hS : S.det ≠ 0 := by
    rw [←(binding V p (agrees_patch h₁)).det_act S, return_binding h₁]
    exact hU
  have ha : AnalyticOnNhd ℂ A (punctured P) := fun _ h => C.analytic_connection h
  obtain ⟨c, hc⟩ := scalar_return ha hx hy hf hR hm γ δ hh hS
  have he := congrArg e.act hc
  rw [e.act_mul, e.act_mul,←ht.project_act,←hp.project_act,
    ←RationalChange.act_inv_matrix _ hS, return_binding h₁, return_binding h₂] at he
  have hu : B.proj.l U⁻¹ * B.proj.l U = 1 := by
    apply mul_eq_one_comm.mp
    rw [←B.proj.l_mul hs, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hU), B.proj.l_one]
  refine ⟨c, ?_⟩
  have ha : e.act (c • R.l) = c • e.act R.l := by simp [RationalChange.act]
  simpa only [U, mul_assoc, hu, mul_one, ha, smul_mul_assoc] using congrArg (· * B.proj.l U) he

end Block
end
end ZilberPink.Fuchsian.SpinSquare.Permuted

namespace ZilberPink.HalfTurns.SO
open Matrix
noncomputable section
variable {K : Type} [Field K] {Q : M3 K}

/-- Read a projective relation in the ternary special orthogonal group.
The two scalar factors can be the determinants of the ordinary returns. -/
theorem intertwine_projective (ι : K →+* ℂ) (hQ : Q.det ≠ 0) {u v w : SO Q}
    {A B R : M3 ℂ} {a b c : ℂ} (hb : b ≠ 0)
    (hu : u.val.val.map ι = a • A) (hv : v.val.val.map ι = b • B)
    (hw : w.val.val.map ι = R) (he : A * R = c • (R * B)) : u * w = w * v := by
  let T := (u*w)*(w*v)⁻¹
  let k := a*c/b
  have h : (u*w).val.val.map ι = k • (w*v).val.val.map ι := by
    change (u.val.val * w.val.val).map ι = (a*c/b) • (w.val.val * v.val.val).map ι
    rw [Matrix.map_mul, Matrix.map_mul, hu, hv, hw, smul_mul_assoc, mul_smul_comm, he,
      smul_smul, smul_smul, div_mul_cancel₀ _ hb]
  have ht : T.val.val.map ι = k • (1 : M3 ℂ) := by
    change ((u*w).val.val * (w*v)⁻¹.val.val).map ι = _
    have hh : (w*v).val.val * (w*v)⁻¹.val.val = 1 := (w*v).val.val_inv
    rw [Matrix.map_mul, h, smul_mul_assoc,←Matrix.map_mul, hh]
    simp
  apply mul_inv_eq_one.mp
  apply SO.scalar hQ T (c := T.val.val 0 0)
  have hc : ι (T.val.val 0 0) = k := by simpa using congrArg (fun M : M3 ℂ => M 0 0) ht
  ext i j
  apply ι.injective
  have h := congrArg (fun M : M3 ℂ => M i j) ht
  by_cases e : i = j <;> simpa [e, hc] using h

end
end ZilberPink.HalfTurns.SO

/-!
## Paths may permute the local blocks. Every target has a rationally isometric source
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Filter AffineLine PathCover
open scoped Topology
noncomputable section
variable {r : ℕ}

theorem Block.Identifies.mul {L T B : Block r} {R S : RationalChange r} {e f : RationalChange 3}
    (h : T.Identifies B R e) (k : L.Identifies T S f) : L.Identifies B (R*S) (e*f) := by
  refine ⟨?_, ?_, fun u w => ?_⟩
  · rw [RationalChange.mul_l, Matrix.mul_assoc, k.1,←Matrix.mul_assoc, h.1, Matrix.mul_assoc, RationalChange.mul_l]
  · rw [RationalChange.mul_l,←Matrix.mul_assoc, h.2.1, Matrix.mul_assoc, k.2.1,←Matrix.mul_assoc, RationalChange.mul_l]
  · rw [RationalChange.mul_l,←mulVec_mulVec,←mulVec_mulVec, h.2.2, k.2.2]

namespace Blocks
variable {P : Finset ℂ} {V : Variation (model P) r} {ι : Type} [Fintype ι] (K : Blocks V ι)

private def Permutes (R : RationalChange r) :=
  ∀ k, ∃ j e, (K.part j).Identifies (K.part k) R e

private theorem permutes_mul {R S : RationalChange r} (h : K.Permutes R) (k : K.Permutes S) :
    K.Permutes (R*S) := by
  intro i
  obtain ⟨j, e, he⟩ := h i
  obtain ⟨l, f, hf⟩ := k j
  exact ⟨l, e*f, he.mul hf⟩

private theorem along {x y : (model P).Points} (p : Path x y) : K.Permutes (V.transportChange p) := by
  let F t := K.Permutes (V.transportAlong p t)
  have hc : IsLocallyConstant F := by
    refine (IsLocallyConstant.iff_eventually_eq F).mpr fun t => ?_
    filter_upwards [V.transportAlong_near p t] with u hu
    obtain ⟨h, he⟩ := hu
    let k := V.covers ((model P).value (p u))
    change V.transition h k * V.transportAlong p u = V.transportAlong p t at he
    apply propext
    dsimp only [F]
    rw [←he]
    refine ⟨K.permutes_mul (K.change _ _ _ k h), fun hh => ?_⟩
    simpa only [←mul_assoc, V.transition_mul, V.transition_self, one_mul] using K.permutes_mul (K.change _ _ _ h k) hh
  have h₀ : F 0 := by
    intro j
    refine ⟨j, 1, ?_⟩
    simp [Block.Identifies, V.transportAlong_zero, RationalChange.ofLattice, LinearMap.toMatrix'_id]
  have h₁ : F 1 := (hc.apply_eq_of_preconnectedSpace 0 1) ▸ h₀
  simpa only [F, V.transportAlong_one] using h₁

theorem binding_part {x b : punctured P} (p : Path x b) {i : Space P}
    (hi : RiemannCover.mark x ∈ V.patch i) (k : ι) :
    ∃ j e, (K.part j).Identifies (K.part k) (binding V p hi) e :=
  K.permutes_mul (K.along (p.map (classicalLine P).continuous)) (K.change _ _ _ hi (V.covers _)) k

end Blocks
end
end ZilberPink.Fuchsian.SpinSquare.Permuted
