import ZilberPink.FilteredLie.Arithmetic

/-!
# Point groups and projectors over one coefficient field
-/

/-!
## Rational conjugates of connected groups

For a connected rational algebraic group, rationality of the
Lie algebra in new coordinates implies rationality of the group
in those coordinates. The comparison itself can be irrational.
-/

namespace ZilberPink.Coordinates.GradingProjector
open Matrix Descent FlagJets.Recenter Set
open private RationalGroup.maps_component_of_normalizes from ZilberPink.BKUAnchorSimpleComponent
noncomputable section

variable {r : ℕ} {E : Mat r} {G : Set (Mat r)}

/-- The group in new coordinates. -/
def carriedGroup (E : Mat r) (G : Set (Mat r)) : Set (Mat r) := sandwich E E⁻¹ '' G

private theorem inner_cancel (he : E.det ≠ 0) (X : Mat r) : E⁻¹ * (E * X * E⁻¹) * E = X := by
  have hu := isUnit_iff_ne_zero.mpr he
  simp only [mul_assoc, nonsing_inv_mul _ hu, mul_one, nonsing_inv_mul_cancel_left _ _ hu]

private theorem outer_cancel (he : E.det ≠ 0) (X : Mat r) : E * (E⁻¹ * X * E) * E⁻¹ = X := by
  have hu := isUnit_iff_ne_zero.mpr he
  simp only [mul_assoc, mul_nonsing_inv _ hu, mul_one, mul_nonsing_inv_cancel_left _ _ hu]

theorem mem_carriedGroup (he : E.det ≠ 0) {X : Mat r} :
    X ∈ carriedGroup E G ↔ E⁻¹ * X * E ∈ G := by
  refine ⟨?_, fun h => ⟨_, h, outer_cancel he X⟩⟩
  rintro ⟨A, ha, rfl⟩
  change E⁻¹ * (E * A * E⁻¹) * E ∈ G
  rwa [inner_cancel he]

theorem mem_carried (he : E.det ≠ 0) {R : Submodule ℂ (Mat r)} {X : Mat r} :
    X ∈ carried E R ↔ E⁻¹ * X * E ∈ R := mem_carriedGroup (G := R) he

variable (hG : RationalGroup G) (he : E.det ≠ 0)

include hG he in
private theorem carriedGroup_map (hc : IsPreconnected G) (hr : RationalSpace (carried E (lieSpace hG)))
    (σ : ℂ ≃+* ℂ) (T : Mat r) (ht : T ∈ carriedGroup E G) : T.map σ ∈ carriedGroup E G := by
  let L := E⁻¹ * E.map σ
  have hu := isUnit_iff_ne_zero.mpr he
  have hi : (E.map σ)⁻¹ = E⁻¹.map σ := by
    apply inv_eq_right_inv
    rw [←mul_map_equiv, mul_nonsing_inv _ hu]
    exact map_one σ.toRingHom.mapMatrix
  have hm (X : Mat r) : L * X.map σ * L⁻¹ = E⁻¹ * (E * X * E⁻¹).map σ * E := by
    simp only [L, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hu, hi, mul_map_equiv, mul_assoc]
  have hn : L ∈ normalizer (lieSpace hG) := by
    refine ⟨mul_det (inv_det he) (det_map_equiv he), fun X hx => ?_⟩
    have hX : (X.map σ.symm).map σ = X := by ext; simp
    rw [← hX, hm]
    exact (mem_carried he).mp (hr σ _ ⟨_, hG.map_mem_lie σ.symm hx, rfl⟩)
  obtain ⟨X, hx, rfl⟩ := ht
  apply (mem_carriedGroup he).mpr
  change E⁻¹ * (E * X * E⁻¹).map σ * E ∈ G
  rw [←hm]
  exact connectedComponentIn_subset _ _ (RationalGroup.maps_component_of_normalizes hG hn
    (hc.subset_connectedComponentIn hG.one_mem Subset.rfl (hG.map_mem σ hx)))

include hG he in
theorem rational_carriedGroup (hc : IsPreconnected G) (hr : RationalSpace (carried E (lieSpace hG))) :
    RationalGroup (carriedGroup E G) := by
  let H := carriedGroup E G
  have hu := isUnit_iff_ne_zero.mpr he
  have hd (T : Mat r) (ht : T ∈ H) : T.det ≠ 0 := by
    obtain ⟨X, hx, rfl⟩ := ht
    exact mul_det (mul_det he (hG.det_ne hx)) (inv_det he)
  have h₁ : 1 ∈ H := (mem_carriedGroup he).mpr (by rw [mul_one, nonsing_inv_mul _ hu]; exact hG.one_mem)
  have hm : ∀ A ∈ H, ∀ B ∈ H, A * B ∈ H := by
    rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩
    refine ⟨A*B, hG.mul_mem _ ha _ hb, ?_⟩
    change E * (A * B) * E⁻¹ = E * A * E⁻¹ * (E * B * E⁻¹)
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]
  have hh : RationalGroup (frameClosure H) :=
    RegularHom.rational_closure h₁ hm (carriedGroup_map hG he hc hr)
  have hf : ∀ i j, FrameRegular (fun X : Mat r => (E⁻¹ * X * E) i j) := fun i j =>
    FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.const (E⁻¹ i l)).mul (FrameRegular.entry l k)).mul (FrameRegular.const (E k j))
  have hi : MapsTo (fun X => E⁻¹ * X * E) (frameClosure H) G :=
    hG.mapsTo_frameClosure hf hd (fun _ hx => mul_det (mul_det (inv_det he) hx.1) he)
      (fun _ hx => (mem_carriedGroup he).mp hx)
  have heq : frameClosure H = H := Subset.antisymm
    (fun _ hx => (mem_carriedGroup he).mpr (hi hx)) (fun x hx => ⟨hd x hx, fun _ hp => hp x hx⟩)
  rwa [heq] at hh

include hG he in
theorem lie_carriedGroup (hH : RationalGroup (carriedGroup E G)) :
    lieSpace hH = carried E (lieSpace hG) := by
  have hu := isUnit_iff_ne_zero.mpr he
  apply le_antisymm
  · intro X hx
    apply (mem_carried he).mpr
    exact sandwich_lie_of_mapsTo (A := E⁻¹) (C := E) (fun _ ht => (mem_carriedGroup he).mp ht)
      (by change E⁻¹ * 1 * E = 1; rw [mul_one, nonsing_inv_mul _ hu]) hx
  rintro _ ⟨X,hx,rfl⟩
  exact sandwich_lie_of_mapsTo (S := G) (U := carriedGroup E G) (A := E) (C := E⁻¹) (fun _ ht => ⟨_, ht, rfl⟩)
    (by change E * 1 * E⁻¹ = 1; rw [mul_one, mul_nonsing_inv _ hu]) hx

include hG he in
theorem rational_carriedGroup_iff (hc : IsPreconnected G) :
    RationalGroup (carriedGroup E G) ↔ RationalSpace (carried E (lieSpace hG)) := by
  refine ⟨fun h => ?_, rational_carriedGroup hG he hc⟩
  rw [←lie_carriedGroup hG he h]
  exact GradingLie.rational_lie h

variable {w : ℤ} {a : Fin r → ℤ} {C D : Mat r} {Q Q' : Matrix (Fin r) (Fin r) ℚ}
    {σ : ℂ ≃+* ℂ} (hC : Polarized w a Q C) (hD : Polarized w a Q' D)

include he hC hD in
/-- Compare two pure polarized fibers. The semilinear map matches
the filtrations and need not preserve the polarizations. -/
theorem polarized_group_le_of_carried
    (hf : ∀ p, step a (E * C.map σ) p = step a D p)
    (hr : RationalSpace (carried E (lieSpace (rational_pointGroup w a C hC.basis)))) :
    pointGroup w a D ⊆ carriedGroup E (pointGroup w a C) := by
  have h := rational_pointGroup w a C hC.basis
  have hH := rational_carriedGroup h he (isConnected_pointGroup w a hC.basis).isPreconnected hr
  have hb := mul_det he hC.basis
  have ht : hodgeTorus w a (E*C) ⊆ carriedGroup E (pointGroup w a C) := by
    rintro T ⟨z,hz,hT⟩
    rw [(torusOperator_iff w a (E*C) hb z T).mpr hT]
    refine ⟨torusOperator w a C z, torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hC.basis hz), ?_⟩
    change E * torusOperator w a C z * E⁻¹ = torusOperator w a (E*C) z
    simp only [torusOperator, Matrix.mul_inv_rev, mul_assoc]
  apply (hH.grade_mem_iff hD.basis hb ht).mp
  change grade w a D ∈ lieSpace hH
  rw [lie_carriedGroup h he hH]
  exact semilinear_grade hC hD he hf (carried_eq (GradingLie.rational_lie h) E σ)
    (GradingLie.rational_lie h) (GradingLie.closed_lie h) (grade_mem_lie _ _ _ hC.basis)
    (hr (starRingAut (R := ℂ)))

include he in
theorem finrank_carried (R : Submodule ℂ (Mat r)) :
    Module.finrank ℂ (carried E R) = Module.finrank ℂ R := by
  have hi : Function.LeftInverse (sandwich E⁻¹ E) (sandwich E E⁻¹) := inner_cancel he
  exact (Submodule.equivMapOfInjective _ hi.injective R).finrank_eq.symm

private theorem preconnected_carriedGroup (hc : IsPreconnected G) : IsPreconnected (carriedGroup E G) := by
  exact hc.image (fun X => E * X * E⁻¹) (by fun_prop)

variable {B : ModelObj} {V : Variation B.M r} {x y : B.X}
    (hf : ∀ p, step V.label (E * (V.H x x).map σ) p = step V.label (V.H y y) p)
    (hr : RationalSpace (carried E (V.pointLieSpace x)))
local notation "Gₓ" => pointGroup V.weight V.label (V.H x x)
local notation "Gᵧ" => pointGroup V.weight V.label (V.H y y)

include he hf hr in
theorem pointGroup_le_of_carried : Gᵧ ⊆ carriedGroup E Gₓ :=
  polarized_group_le_of_carried he (V.polarized x x (V.covers x)) (V.polarized y y (V.covers y)) hf hr

include he hf hr in
theorem pointLieSpace_le_of_carried : V.pointLieSpace y ≤ carried E (V.pointLieSpace x) := by
  have h := rational_pointGroup V.weight V.label (V.H x x) (V.polarized x x (V.covers x)).basis
  have hc := (isConnected_pointGroup V.weight V.label (V.polarized x x (V.covers x)).basis).isPreconnected
  have hk := rational_carriedGroup h he hc hr
  exact (lieSpace_mono (rational_pointGroup _ _ _ (V.polarized y y (V.covers y)).basis) hk
    (pointGroup_le_of_carried (B := B) he hf hr)).trans (lie_carriedGroup h he hk).le

include he hf hr in
/-- Equal Lie dimensions upgrade one rational transport to equality.
The inverse comparison need not be tested. -/
theorem pointGroup_eq_of_carried
    (hd : Module.finrank ℂ (V.pointLieSpace x) ≤ Module.finrank ℂ (V.pointLieSpace y)) :
    Gᵧ = carriedGroup E Gₓ ∧ V.pointLieSpace y = carried E (V.pointLieSpace x) := by
  have hl := Submodule.eq_of_le_of_finrank_le (pointLieSpace_le_of_carried (B := B) he hf hr)
    ((finrank_carried he _).le.trans hd)
  refine ⟨Subset.antisymm (pointGroup_le_of_carried (B := B) he hf hr) ?_, hl⟩
  have h := rational_pointGroup V.weight V.label (V.H x x) (V.polarized x x (V.covers x)).basis
  have hc := (isConnected_pointGroup V.weight V.label (V.polarized x x (V.covers x)).basis).isPreconnected
  have hk := rational_carriedGroup h he hc hr
  have hy := rational_pointGroup V.weight V.label (V.H y y) (V.polarized y y (V.covers y)).basis
  have hi := (hk.component_subset_iff_lie hy).mpr ((lie_carriedGroup h he hk).le.trans hl.ge)
  exact ((preconnected_carriedGroup hc).subset_connectedComponentIn hk.one_mem Subset.rfl).trans
    (hi.trans (connectedComponentIn_subset _ _))

include he hf hr in
/-- Rationality in both directions gives equality of the groups and
Lie spaces. The inverse semilinear matrix is σ⁻¹(E⁻¹). -/
theorem pointGroup_eq_of_carried_inverse
    (hs : RationalSpace (carried (E⁻¹.map σ.symm) (V.pointLieSpace y))) :
    Gᵧ = carriedGroup E Gₓ ∧ V.pointLieSpace y = carried E (V.pointLieSpace x) := by
  let L := E⁻¹.map σ.symm
  have hL : L.det ≠ 0 := det_map_equiv (inv_det he)
  have hf' (p) : step V.label (L * (V.H y y).map σ.symm) p = step V.label (V.H x x) p := by
    have h := step_mul_congr E⁻¹ (hf p)
    rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)] at h
    have hh : ((V.H x x).map σ).map σ.symm = V.H x x := by ext; simp
    unfold L
    rw [←mul_map_equiv, step_map_equiv, ←h, ←step_map_equiv, hh]
  exact pointGroup_eq_of_carried (B := B) he hf hr
    ((Submodule.finrank_mono (pointLieSpace_le_of_carried (B := B) hL hf' hs)).trans (finrank_carried hL _).le)

end
end ZilberPink.Coordinates.GradingProjector

/-!
## Point projectors in filtered connection charts

The trace pairing detects equality of the transported projectors
with no isometry or weight restriction. This identifies exact
Betti Lie comparison with entrywise conjugation in every chart.
-/

namespace ZilberPink.Coordinates.GradingProjector
open Matrix EndHodge
open private moved_trace from ZilberPink.FilteredLie.Projectors
noncomputable section

variable {r : ℕ} {E : Mat r} {w w' : ℤ} {a a' : Fin r → ℤ}
    {Q Q' : Matrix (Fin r) (Fin r) ℚ} {B B' : Mat r}

/-- The two polarizations, weights and labels may differ. -/
theorem polarized_moved_iff (h : Polarized w a Q B) (h' : Polarized w' a' Q' B')
    (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a B h.basis))))
    (P' : Projector (form Q') (subspace (lieSpace (rational_pointGroup w' a' B' h'.basis))))
    (he : E.det ≠ 0) :
    carried E (lieSpace (rational_pointGroup w a B h.basis)) =
      lieSpace (rational_pointGroup w' a' B' h'.basis) ↔ moved E P.val = P'.val := by
  let M := moved E P.val
  let N := P'.val
  constructor
  · intro hs
    have hm (v) : N.mulVec (M.mulVec v) = M.mulVec v :=
      P'.fixes _ (hs ▸ moved_lands P v)
    have hn (v) : M.mulVec (N.mulVec v) = N.mulVec v :=
      moved_fixes P he _ (hs.symm ▸ P'.lands v)
    have ht (v u) : (unpack (N.mulVec v) * unpack u).trace = (unpack v * unpack (N.mulVec u)).trace := by
      simpa only [projectLie, pack_unpack] using projectLie_selfAdjoint h' P' (unpack v) (unpack u)
    have hu (v u) : (unpack (M.mulVec v) * unpack u).trace = (unpack v * unpack (M.mulVec u)).trace :=
      moved_trace h P he v u
    refine Matrix.ext_iff_mulVec.mpr fun v => (unpackEquiv r).injective ?_
    change unpack (M.mulVec v) = unpack (N.mulVec v)
    refine Matrix.ext_iff_trace_mul_right.mpr fun X => ?_
    rw [←unpack_pack X, ←hm v, ht, hu, hn, ht]
  intro ht
  apply le_antisymm
  · intro X hx
    have he' := moved_fixes P he (pack X) (by rwa [mem_subspace, unpack_pack])
    rw [ht] at he'
    simpa only [he', mem_subspace, unpack_pack] using P'.lands (pack X)
  intro X hx
  have he' := P'.fixes (pack X) (by rwa [mem_subspace, unpack_pack])
  simpa only [ht, he', mem_subspace, unpack_pack] using moved_lands (E := E) P (pack X)

theorem carried_iff_moved {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (x y : X) (he : E.det ≠ 0) :
    carried E (V.pointLieSpace x) = V.pointLieSpace y ↔
      moved E (V.gradingProjector x).val = (V.gradingProjector y).val :=
  polarized_moved_iff (V.polarized x x (V.covers x)) (V.polarized y y (V.covers y))
    (V.gradingProjector x) (V.gradingProjector y) he

theorem moved_comp (U T : Mat r) (P : Mat (r*r)) : moved U (moved T P) = moved (U*T) P := by
  simp only [moved, action_mul, Matrix.mul_inv_rev, mul_assoc]

theorem moved_one (P : Mat (r*r)) : moved (1 : Mat r) P = P := by
  rw [moved, action_one, inv_one, one_mul, mul_one]

theorem moved_map (he : E.det ≠ 0) (P : Mat (r*r)) (σ : ℂ ≃+* ℂ) :
    (moved E P).map σ = moved (E.map σ) (P.map σ) := by
  have hi : ((action E)⁻¹).map σ = ((action E).map σ)⁻¹ :=
    EndHodge.map_inv σ.toRingHom (action_det_ne he)
  simp only [moved, action_map σ he, Descent.mul_map_equiv, hi]

end
end ZilberPink.Coordinates.GradingProjector

namespace ZilberPink.Coordinates.Descent.ZariskiPresentation
open Matrix AffinePrincipal PlaneVariation GradingProjector FlagJets.Recenter Set
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}
    {J : Operation r} (T : ZariskiPresentation (hp := hp) V J)

/-- Matrix of the point Lie projector in the frame of chart i. -/
def chartProjector (i : T.I) (x : part p) : Mat (r*r) :=
  moved (T.F i x)⁻¹ (V.gradingProjector x).val

variable {i : T.I} {x y : part p} {σ : ℂ ≃+* ℂ}

/-- Entrywise conjugacy of the projector in any chart containing
the source is equivalent to exact transport in the Betti markings. -/
theorem chartProjector_iff (hs : T.Fixed σ) (he : σ ∘ coord x = coord y)
    (hx : coord x ∈ (T.B i).domain) :
    carried (T.transport x y σ) (V.pointLieSpace x) = V.pointLieSpace y ↔
      (T.chartProjector i x).map σ = T.chartProjector i y := by
  have h₁ := T.frame_det hx
  have h₂ := isUnit_iff_ne_zero.mpr (T.frame_det ((T.B i).mem_conjugate (hs.1 i) he hx))
  have hi : ((T.F i x)⁻¹).map σ = ((T.F i x).map σ)⁻¹ := EndHodge.map_inv σ.toRingHom h₁
  rw [carried_iff_moved V x y (T.transport_det hs he), T.transport_eq hs he hx, ←moved_comp,
    chartProjector, chartProjector, moved_map (inv_det h₁), hi, (V.gradingProjector x).rational σ]
  constructor
  · intro ht
    rw [←ht, moved_comp, nonsing_inv_mul _ h₂, moved_one]
  intro ht
  rw [ht, moved_comp, mul_nonsing_inv _ h₂, moved_one]

/-- Descent at a single point uses only comparisons in its
stabilizer. No countability restriction on the field is needed. -/
theorem chartProjector_mem_iff (K : IntermediateField ℚ ℂ)
    (hk : ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ K, τ a = a) → T.Fixed τ)
    (hx : coord x ∈ (T.B i).domain) :
    (∀ j k, T.chartProjector i x j k ∈ IntermediateField.adjoin K (range (coord x))) ↔
      ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ K, τ a = a) → τ ∘ coord x = coord x →
        carried (T.transport x x τ) (V.pointLieSpace x) = V.pointLieSpace x := by
  constructor
  · intro h τ ht he
    apply (T.chartProjector_iff (hk τ ht) he hx).mpr
    ext j k
    refine IntermediateField.adjoin_induction K (p := fun t _ => τ t = t) ?_ ?_ ?_ ?_ ?_ (h j k)
    · rintro _ ⟨m,rfl⟩
      exact congrFun he m
    · exact fun a => ht a.val a.property
    · intro a b _ _ ha hb
      rw [map_add,ha,hb]
    · intro a _ ha
      rw [map_inv₀,ha]
    intro a b _ _ ha hb
    rw [map_mul,ha,hb]
  intro h j k
  refine mem_adjoin_of_fixed K fun τ ht he => ?_
  exact congrArg (fun M : Mat (r*r) => M j k) ((T.chartProjector_iff (hk τ ht) he hx).mp (h τ ht he))

end
end ZilberPink.Coordinates.Descent.ZariskiPresentation

/-!
## Uniform comparison in an arithmetic frame

Rationality is tested in the Betti markings. It implies exactness
when tested in both directions. The field in the conclusion is
independent of the point, the chart and the dimension of the point
Mumford–Tate group.
-/

namespace ZilberPink.Coordinates.Descent.ZariskiPresentation
open Matrix AffinePrincipal GradingProjector Set
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}
    {J : PlaneVariation.Operation r} {T : ZariskiPresentation (hp := hp) V J}
    {σ : ℂ ≃+* ℂ} {x y : part p}

private theorem Fixed.symm (h : T.Fixed σ) : T.Fixed σ.symm := by
  have he {q : Poly d} (hq : Fixes σ q) : Fixes σ.symm q :=
    fun i => σ.injective ((σ.apply_symm_apply _).trans (hq i).symm)
  exact ⟨fun i => ⟨he (h.1 i).1,fun j => he ((h.1 i).2 j)⟩,
    fun i j => ⟨he (h.2 i j).1,fun k => he ((h.2 i j).2 k)⟩⟩

/-- This uses all automorphisms fixing the presentation, including
ones that move algebraic numbers. -/
def RationalTransport (T : ZariskiPresentation (hp := hp) V J) : Prop :=
  ∀ (σ : ℂ ≃+* ℂ), T.Fixed σ → ∀ x y, σ ∘ coord x = coord y →
    RationalSpace (carried (T.transport x y σ) (V.pointLieSpace x))

namespace RationalTransport
variable (h : T.RationalTransport)
include h

theorem equalities (hs : T.Fixed σ) (he : σ ∘ coord x = coord y) :
    pointGroup V.weight V.label (V.H y y) = carriedGroup (T.transport x y σ)
      (pointGroup V.weight V.label (V.H x x)) ∧
    V.pointLieSpace y = carried (T.transport x y σ) (V.pointLieSpace x) := by
  have hi : σ.symm ∘ coord y = coord x := by rw [←he]; exact funext fun _ => σ.symm_apply_apply _
  have hd := T.transport_det hs.symm hi
  have hl := pointLieSpace_le_of_carried (B := obj p hp) hd (T.transport_flags hs.symm hi)
    (h _ hs.symm _ _ hi)
  exact pointGroup_eq_of_carried (B := obj p hp) (T.transport_det hs he)
    (T.transport_flags hs he) (h _ hs _ _ he)
    ((Submodule.finrank_mono hl).trans_eq (finrank_carried hd _))

theorem rank_eq (hs : T.Fixed σ) (he : σ ∘ coord x = coord y) :
    V.pointOrbitRank x = V.pointOrbitRank y := by
  have hi : σ.symm ∘ coord y = coord x := by rw [←he]; exact funext fun _ => σ.symm_apply_apply _
  exact le_antisymm
    (pointRank_le_of_carried (B := obj p hp) (T.transport_det hs.symm hi)
      (T.transport_flags hs.symm hi) (h _ hs.symm _ _ hi))
    (pointRank_le_of_carried (B := obj p hp) (T.transport_det hs he)
      (T.transport_flags hs he) (h _ hs _ _ he))

/-- A single number field works simultaneously, also at algebraic
points. The entries are in the indicated local frame. -/
theorem number_field (ha : PrimeChart.ArithmeticProjection.Algebraic p) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      (∀ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) → T.Fixed σ ∧ ∀ x : part p, ∃ y : part p, σ ∘ coord x = coord y) ∧
      (∀ i x, coord x ∈ (T.B i).domain → ∀ j k,
        T.chartProjector i x j k ∈ IntermediateField.adjoin K (range (coord x))) ∧
      V.RationalLossWitnesses (C := obj p hp) K coord := by
  obtain ⟨K,hK,hf⟩ := T.exists_field_base ha
  have hs (σ : ℂ ≃+* ℂ) (hc : ∀ c ∈ K, σ c = c) (x : part p) : ∃ y : part p, σ ∘ coord x = coord y := by
    have hx : MvPolynomial.eval (σ ∘ coord x) p ≠ 0 := by
      rw [← (hf σ hc).2]
      exact (map_ne_zero σ).mpr (back p x).property
    let y : region p := ⟨σ ∘ coord x,hx⟩
    exact ⟨into p y,by simp [coord,y]⟩
  refine ⟨K,hK,fun σ hc => ⟨(hf σ hc).1,hs σ hc⟩,?_,?_⟩
  · intro i x hx
    exact (T.chartProjector_mem_iff K (fun σ hc => (hf σ hc).1) hx).mpr
      fun σ hc he => (h.equalities (hf σ hc).1 he).2.symm
  intro x _ σ hc
  obtain ⟨y,he⟩ := hs σ hc x
  have hz := (hf σ hc).1
  exact ⟨y,_,he,T.transport_det hz he,T.transport_flags hz he,h σ hz x y he⟩

end RationalTransport
end
end ZilberPink.Coordinates.Descent.ZariskiPresentation
