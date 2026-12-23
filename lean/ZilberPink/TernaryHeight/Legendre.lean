import ZilberPink.Recenter.LegendreSquare

/-!
# Legendre comparison for a split ternary fiber
-/

/-!
## The moving adjoint of the Legendre family

At every point this rank-three variation embeds in the elliptic
endomorphisms as their full trace-zero subspace.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Legendre Legendre.Factors Fuchsian.SpinSquare Matrix EndHodge
open FlagJets.Recenter.LegendreSquare (split moving)
noncomputable section

private theorem positive : 0 < usual.variation.data.p (whole line.X) := by rw [usual_period]; decide

private theorem ternary : SplitTernary (S := line) moving :=
  elliptic_split (S := line) split positive

def prototype : Variation line.M 3 := ternary.choose

theorem prototype_weight : prototype.weight = 0 := ternary.choose_spec.choose

theorem prototype_eq : moving = ⟨3, prototype, prototype_weight⟩ :=
  ternary.choose_spec.choose_spec.1

theorem prototype_positive : 0 < prototype.data.p (whole line.X) := by
  have h : 0 < moving.V.data.p (whole line.X) :=
    (IrreducibleFactors.factor_of_two (B := line) split positive).positive
  rwa [prototype_eq] at h

theorem prototype_represents : usual.variation.LocalHodgeRepresentation prototype := by
  have h : usual.variation.LocalHodgeRepresentation moving.V :=
    usual.variation.endSubsystem_representation line.smooth _ split.moving
  rwa [prototype_eq] at h

private theorem traceless_change {s : ℕ} {E F : IntegralEmbedding (2*2) s}
    (h : E.space ≤ subspace (Transvection.traceless 2)) (e : RationalChange 2)
    (he : F.A = action e.l * E.A) : F.space ≤ subspace (Transvection.traceless 2) := by
  rintro _ ⟨v, rfl⟩
  have ht : (unpack (r := 2) (E.A.mulVec v)).trace = 0 := h ⟨v, rfl⟩
  change (unpack (r := 2) (F.A.mulVec v)).trace = 0
  rw [he, ← mulVec_mulVec, action, unpack_mulVec, inv_eq_right_inv e.lv,
    trace_mul_comm, ← mul_assoc, e.vl, one_mul, ht]

private theorem prototype_embeds (y : line.X) :
    ∃ F : IntegralEmbedding (2*2) 3, F.space ≤ subspace (Transvection.traceless 2) ∧
      F.Compatible usual.variation.endomorphisms.label (usual.variation.endomorphisms.H y y)
        prototype.label (prototype.H y y) := by
  let Good (T : WeightedVariation line.M 0) :=
    ∃ F : IntegralEmbedding (2*2) T.r, F.space ≤ subspace (Transvection.traceless 2) ∧
      F.Compatible usual.variation.endomorphisms.label (usual.variation.endomorphisms.H y y)
        T.V.label (T.V.H y y)
  change Good ⟨3, prototype, prototype_weight⟩
  rw [← prototype_eq]
  have ht : split.E.space ≤ subspace (Transvection.traceless 2) := by
    rw [split.monodromy]
    refine (usual.variation.monodromySpace_le_derivedSpan line.smooth _).trans ?_
    have ha (G : Set (Mat 2)) : derivedSpan G ≤ Transvection.traceless 2 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨A, _, B, _, rfl⟩
      exact Transvection.bracket_traceless A B
    exact fun _ hv => ha _ hv
  obtain ⟨F, he, hc, _⟩ := usual.variation.endSubsystem_original line.smooth _ split.moving
  exact ⟨F y, traceless_change ht (usual.variation.referenceTransport _ y).reverse (he y),
    hc y y (usual.variation.mem_connectedPatch y)⟩

private theorem pencil_basis (E : IntegralEmbedding (2*2) 3)
    (h : E.space ≤ subspace (Transvection.traceless 2)) :
    ∃ f : RationalChange 3, E.A = pencilMap * f.l := by
  let C : Square 3 ℚ := fun i j => ![(E.entry 1 j : ℚ), (E.entry 3 j : ℚ), -(E.entry 2 j : ℚ)] i
  let M := C.map (algebraMap ℚ ℂ)
  have he : E.A = pencilMap * M := by
    ext k j
    have hm : E.A.col j ∈ E.space := ⟨Pi.single j 1, by simp⟩
    have ht : (unpack (r := 2) (E.A.col j)).trace = 0 := h hm
    rw [trace_fin_two] at ht
    change E.A 0 j + E.A 3 j = 0 at ht
    change E.A k j = pencilMap.mulVec (M.col j) k
    rw [pencilMap_apply]
    obtain ⟨l, i, rfl⟩ := EndHodge.exists_index (r := 2) k
    rw [pack_index]
    fin_cases l <;> fin_cases i <;>
      simp [pencil, M, C, IntegralEmbedding.A, Segre.index, finProdFinEquiv]
    exact eq_neg_of_add_eq_zero_left ht
  have hm : M.det ≠ 0 := det_ne_zero_of_left_inverse
    (show E.L * pencilMap * M = 1 by rw [Matrix.mul_assoc, ← he, E.LA])
  have hd : C.det ≠ 0 := fun hc => hm (by
    change ((algebraMap ℚ ℂ).mapMatrix C).det = 0
    rw [← RingHom.map_det, hc, map_zero])
  exact ⟨changeOfMatrix C hd, he⟩

private theorem period_embeds {τ : ℂ} (ht : 0 < τ.im) :
    ∃ (y : line.X) (E : IntegralEmbedding (2*2) 3),
      E.space ≤ subspace (Transvection.traceless 2) ∧
      E.Compatible (EndHodge.label UpperCharts.label) (action (UpperCharts.splitting τ))
        prototype.label (prototype.H y y) := by
  obtain ⟨b, hb, hb', g, hg⟩ := Delta.exists_period ht
  let y := AffineLine.of b (F := twice) (by simp [twice, hb, hb'])
  let s := (Patch.pick b).value b
  have hs : 0 < s.im := (Patch.pick b).positive_value (Patch.covers hb hb')
  let c := CM.modularChange g
  have hm : Matches c.l s τ := by
    change CM.row g s 0 = τ * CM.row g s 1
    exact (div_eq_iff (CM.row_ne (by rw [g.property]; exact zero_lt_one) hs)).mp hg
  have hH : usual.variation.H y y = UpperCharts.splitting s := by
    change UpperCharts.splitting ((Patch.pick (b-0)).value (b-0)) = _
    rw [sub_zero]
  obtain ⟨F, hF, hf⟩ := prototype_embeds y
  have hc := CM.modularChange_integral g
  obtain ⟨E, he⟩ := F.exists_end_change c.reverse ⟨hc.2, hc.1⟩
  change E.A = action c.l * F.A at he
  refine ⟨y, E, traceless_change hF c he, fun t hu => ?_⟩
  have h := hf t hu
  change F.A * _ = torusOperator 0 (EndHodge.label UpperCharts.label) (action (usual.variation.H y y)) t * F.A at h
  rw [hH, ← action_torusOperator 1 _ (UpperCharts.polarized hs).basis hu] at h
  rw [he, ← action_torusOperator 1 _ (UpperCharts.polarized ht).basis hu, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, ← action_mul, hm.intertwines hs ht t, action_mul, Matrix.mul_assoc]

private theorem frame_match (F : Dimension.Frame) (h : Isotropic F.Q) :
    ∃ (y : line.X) (e : RationalChange 3),
      e.TorusMatch 0 F.label F.H 0 prototype.label (prototype.H y y) := by
  obtain ⟨D⟩ := F.ellipticLift h
  obtain ⟨y, E, hE, ht⟩ := period_embeds D.pos
  obtain ⟨f, hf⟩ := pencil_basis E hE
  let e := f⁻¹ * D.e
  have he : E.A * e.l = pencilMap * D.e.l := by
    rw [hf, show e.l = f.v * D.e.l from rfl, ← Matrix.mul_assoc, Matrix.mul_assoc pencilMap f.l f.v,
      f.lv, Matrix.mul_one]
  refine ⟨y, e, fun t hu => ?_⟩
  obtain ⟨C, hC, hc⟩ := D.split.intertwines F.polarized F.shape D.pos D.top hu
  change Mat 3 at C
  change 1 * C = torusOperator 0 F.label F.H t * 1 at hc
  rw [one_mul, mul_one] at hc
  let U := torusOperator 0 (EndHodge.label UpperCharts.label) (action (UpperCharts.splitting D.τ)) t
  have he' : U * (pencilMap * D.e.l) = (pencilMap * D.e.l) * C := hC
  have hf' : E.A * torusOperator 0 prototype.label (prototype.H y y) t = U * E.A := ht t hu
  rw [hc, ← he, ← Matrix.mul_assoc U, ← hf'] at he'
  simpa only [← Matrix.mul_assoc, E.LA, Matrix.one_mul] using congrArg (E.L * ·) he'.symm

/-- Each fiber of an isotropic moving ternary system occurs up to
rational Hodge isomorphism in the fixed Legendre moving adjoint. -/
theorem prototype_match {A : ModelObj} {V : Variation A.M 3} {z : A.X} (hw : V.weight = 0)
    (hp : 0 < V.data.p (whole A.X)) (hi : Isotropic (V.Q z)) (x : A.X) :
    ∃ (y : line.X) (e : RationalChange 3),
      e.TorusMatch V.weight V.label (V.H x x) prototype.weight prototype.label (prototype.H y y) := by
  letI := A.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (A.M.point x) (A.M.point z)
  let g := V.transportChange γ
  have h : Polarized 0 V.label (V.Q z) (g.l * V.H x x) := hw ▸ V.polarized_transportedFrame γ
  let F : Dimension.Frame := ⟨_, _, _, h, shape_of_adjacent h (V.adjacent_of_positive_period hp)⟩
  obtain ⟨y, e, he⟩ := frame_match F hi
  rw [hw, prototype_weight]
  exact ⟨y, e*g, he.mul (g.torusMatch_mul 0 V.label (V.polarized x x (V.covers x)).basis)⟩

end
end ZilberPink.Coordinates.TernaryHeight

/-!
## Matching a split fiber to a power of the Legendre adjoint

The rational blocks need only exist at the given point. The trace of
the splitting identity fixes their number independently of the point.
-/

namespace ZilberPink.Coordinates.TernaryHeight

open Fuchsian.SpinSquare Legendre.Factors Matrix ModelObj
noncomputable section

private abbrev W : WeightedVariation line.M 0 := ⟨3, prototype, prototype_weight⟩

variable {A : ModelObj} {U : WeightedVariation A.M 0} {x : A.X}

private def QuotientAt {B : ModelObj} (V : WeightedVariation B.M 0) (U : WeightedVariation A.M 0) (x : A.X) :=
  ∃ (y : B.X) (P : MTQuotient V.r U.r), P.Compatible 0 V.V.label (V.V.H y y) U.V.label (U.V.H x x)

private theorem frames_match {k : ℕ} (F : Fin k → Dimension.Frame) (h : ∀ i, Isotropic (F i).Q)
    (l : List (Fin k)) :
    QuotientAt (B := origin.power line l.length) (origin.joint line W l.length)
      (A := Dimension.base) (Dimension.joint F l) Joint.mark := by
  induction l with
  | nil =>
    refine ⟨Classical.arbitrary origin.X, MTQuotient.identity 0, fun _ _ => ?_⟩
    exact Matrix.ext fun i _ => Fin.elim0 i
  | cons i l ih =>
    obtain ⟨y, P, hP⟩ := ih
    obtain ⟨z, e, he⟩ := frame_match (F i) (h i)
    have hm : (MTQuotient.ofChange e⁻¹).Compatible 0 prototype.label (prototype.H z z) (F i).label (F i).H :=
      he.inv
    let T := origin.joint line W l.length
    let D := Dimension.joint F l
    rw [List.length_cons, origin.joint_succ]
    exact ⟨⟨y, z⟩, (MTQuotient.ofChange e⁻¹).plus P, hm.plus hP
      (prototype.polarized _ _ (prototype.covers _)).basis (F i).polarized.basis
      (T.V.polarized _ _ (T.V.covers _)).basis (D.V.polarized _ _ (D.V.covers _)).basis⟩

private theorem split_quotient (h : Dimension.SplitFiber (A := A) U x) :
    (origin.joint line W (U.r / 3)).r = U.r ∧
      QuotientAt (B := origin.power line (U.r / 3)) (origin.joint line W (U.r / 3)) U x := by
  obtain ⟨k, F, P, hs, hi⟩ := h
  have hr : k * 3 = U.r := by simpa using hs.dimension_eq.symm
  have hk : U.r / 3 = k := by omega
  rw [hk, PointExcess.power_rank]
  refine ⟨hr, ?_⟩
  have hx := U.V.polarized x x (U.V.covers x)
  rw [U.weight] at hx
  obtain ⟨R, hR⟩ := (hs.quotient hx).preferred Joint.mark
  have he := hR.self.2.2
  rw [(Dimension.joint F Finset.univ.toList).weight] at he
  have hf := frames_match F hi Finset.univ.toList
  rw [show (Finset.univ : Finset (Fin k)).toList.length = k by simp] at hf
  obtain ⟨y, T, hT⟩ := hf
  exact ⟨y, R.comp T, he.comp hT⟩

/-- One power suffices at every split fiber, even when the blocks are
permuted by monodromy. The rational change can depend on the point. -/
theorem splitFiber_match (h : Dimension.SplitFiber (A := A) U x) :
    ∃ (T : Variation (origin.power line (U.r / 3)).M U.r) (hw : T.weight = 0),
      origin.joint line ⟨3, prototype, prototype_weight⟩ (U.r / 3) = ⟨U.r, T, hw⟩ ∧
      ∀ z : A.X, Dimension.SplitFiber (A := A) U z →
        ∃ (y : (origin.power line (U.r / 3)).X) (e : RationalChange U.r),
          e.TorusMatch U.V.weight U.V.label (U.V.H z z) T.weight T.label (T.H y y) := by
  have hr := (split_quotient h).1
  have hm (z) (hz : Dimension.SplitFiber (A := A) U z) := (split_quotient hz).2
  change ∃ T hw, origin.joint line W (U.r / 3) = ⟨U.r, T, hw⟩ ∧ _
  generalize origin.joint line W (U.r / 3) = S at hr hm ⊢
  obtain ⟨r, T, hw⟩ := S
  change r = U.r at hr
  subst r
  refine ⟨T, hw, rfl, fun z hz => ?_⟩
  obtain ⟨y, P, hP⟩ := hm z hz
  let e : RationalChange U.r :=
    ⟨P.q, P.sectionMap, P.right_inv, mul_eq_one_comm.mp P.right_inv,
      fun a b => rational_of_fixed fun σ => congrFun (congrFun (P.rational_q σ) a) b,
      fun a b => rational_of_fixed fun σ => congrFun (congrFun (P.rational_section σ) a) b⟩
  have he : e.TorusMatch 0 T.label (T.H y y) 0 U.V.label (U.V.H z z) := hP
  rw [U.weight, hw]
  exact ⟨y, e⁻¹, he.inv⟩

end
end ZilberPink.Coordinates.TernaryHeight
