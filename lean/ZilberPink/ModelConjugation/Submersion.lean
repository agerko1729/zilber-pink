import ZilberPink.CMSubmersiveRank
import ZilberPink.Geometric.FlagLines
import ZilberPink.PeriodBounds.Frame

/-!
# Generic submersivity in the Zariski topology

On a smooth dense open the flag line is a distinguished column of
an algebraic Pfaffian system. Delete its scalar direction before
computing the rank of the differential.
-/

namespace ZilberPink.Coordinates.Variation
open Matrix Set Filter HorizontalDimension Module
open scoped Topology Matrix.Norms.Elementwise
open private FlagLine.derivative from ZilberPink.PeriodBounds.FlagLine
noncomputable section
variable {B : ModelObj} {d r m n : ℕ}

private theorem flag_stationary (a : Fin r → ℤ) {F : Vec d → Mat r}
    (hF : AnalyticAt ℂ F 0) (hh : (F 0).det ≠ 0) (v : Vec d) :
    (∃ c : ℂ, fderiv ℂ (FlagLine.generator a ∘ F) 0 v = c • FlagLine.generator a (F 0)) ↔
      flagDerivative a F v = 0 := by
  have hd : fderiv ℂ F 0 v = tangent F v := by
    ext i j
    change _ = fderiv ℂ (fun t => F t i j) 0 v
    rw [fderiv_apply (analyticAt_pi_iff.mp hF i).differentiableAt, fderiv_apply hF.differentiableAt]
    rfl
  let X := tangent F v * (F 0)⁻¹
  have he (t : ℂ) : (1 + t • X) * F 0 = F 0 + t • tangent F v := by
    rw [Matrix.add_mul,one_mul,Matrix.smul_mul,show X = _ from rfl,mul_assoc,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hh),mul_one]
  have ht : HasDerivAt (fun t : ℂ => (1 + t • X) * F 0) (tangent F v) 0 := by
    simp only [he]
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0:ℂ)).smul_const (tangent F v)).const_add (F 0)
  have ha := (FlagLine.analyticAt a (F 0)).differentiableAt
  have h := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have ht' : fderiv ℂ (FlagLine.generator a ∘ F) 0 v =
      (fderiv ℂ (FlagLine.rep a) 1 X).mulVec (FlagLine.generator a (F 0)) :=
    (DFunLike.congr_fun (fderiv_comp _ ha hF.differentiableAt) v).trans
      ((congrArg (fderiv ℂ (FlagLine.generator a) (F 0)) hd).trans (h.unique (FlagLine.derivative a (F 0) X)))
  rw [ht',FlagLine.stabilizer a hh]
  change X ∈ parabolic a (F 0) ↔ _
  rw [←lowerCoordinates_eq_zero_iff a (F 0) X (isUnit_iff_ne_zero.mpr hh)]
  change lowerCoordinates a (F 0) (tangent F v * (F 0)⁻¹) = 0 ↔ _
  rw [lowerCoordinates_tangent hh]

private theorem proportional_stationary {f g : Vec d → Vec m}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hn : g 0 ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, c ≠ 0 ∧ f t = c • g t) (v : Vec d) :
    (∃ c : ℂ, fderiv ℂ f 0 v = c • f 0) ↔ (∃ c : ℂ, fderiv ℂ g 0 v = c • g 0) := by
  have aux (a b : Vec d → Vec m) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (hb₀ : b 0 ≠ 0)
      (he : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, c ≠ 0 ∧ a t = c • b t)
      (hs : ∃ c : ℂ, fderiv ℂ b 0 v = c • b 0) : ∃ c : ℂ, fderiv ℂ a 0 v = c • a 0 := by
    obtain ⟨i,hi⟩ : ∃ i, b 0 i ≠ 0 := by by_contra! h; exact hb₀ (funext h)
    let u := fun t => a t i / b t i
    have hbi := analyticAt_pi_iff.mp hb i
    have hu : AnalyticAt ℂ u 0 := (analyticAt_pi_iff.mp ha i).div hbi hi
    have he' : a =ᶠ[𝓝 0] fun t => u t • b t := by
      filter_upwards [he,hbi.continuousAt.eventually_ne hi] with t ht hn
      obtain ⟨c,_,hc⟩ := ht
      simp only [u,hc,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]
    obtain ⟨c,hc,he₀⟩ := he.self_of_nhds
    obtain ⟨s,hs⟩ := hs
    refine ⟨(u 0 * s + fderiv ℂ u 0 v) / c,?_⟩
    rw [he'.fderiv_eq,he₀,smul_smul,div_mul_cancel₀ _ hc,show fderiv ℂ (fun t => u t • b t) 0 = _ from
      (hu.differentiableAt.hasFDerivAt.smul
      hb.differentiableAt.hasFDerivAt).fderiv]
    change u 0 • fderiv ℂ b 0 v + fderiv ℂ u 0 v • b 0 = _
    rw [hs,smul_smul,add_smul]
  obtain ⟨c,hc,h⟩ := he.self_of_nhds
  have hf₀ : f 0 ≠ 0 := by rw [h]; exact smul_ne_zero hc hn
  refine ⟨aux g f hg hf hf₀ ?_,aux f g hf hg hn he⟩
  filter_upwards [he] with t ht
  obtain ⟨c,hc,h⟩ := ht
  exact ⟨c⁻¹,inv_ne_zero hc,by rw [h,inv_smul_smul₀ hc]⟩

private def columnMap (j : Fin m) : Mat m →ₗ[ℂ] Vec m where
  toFun X := X.mulVec (Pi.single j 1)
  map_add' _ _ := Matrix.add_mulVec ..
  map_smul' _ _ := Matrix.smul_mulVec ..

private def residue (j : Fin m) : Mat m →ₗ[ℂ] Mat m where
  toFun X i _ := if i = j then 0 else X i j
  map_add' X Y := by ext i k; by_cases h : i = j <;> simp [h]
  map_smul' c X := by ext i k; by_cases h : i = j <;> simp [h]

private theorem residue_zero (j : Fin m) (X : Mat m) :
    (∃ c : ℂ, columnMap j X = c • columnMap j 1) ↔ residue j X = 0 := by
  change (∃ c : ℂ, X.mulVec (Pi.single j 1) = c • (1 : Mat m).mulVec (Pi.single j 1)) ↔ _
  rw [mulVec_single_one,one_mulVec]
  constructor
  · rintro ⟨c,hc⟩
    ext i k
    change (if i = j then 0 else X i j) = 0
    by_cases h : i = j
    · simp [h]
    simpa [h] using congrFun hc i
  intro h
  refine ⟨X j j,funext fun i => ?_⟩
  by_cases hi : i = j
  · simp [hi]
  have he := congrFun (congrFun h i) j
  change (if i = j then 0 else X i j) = 0 at he
  simpa [hi] using he

private theorem column_kernel {V : Variation B.M r} (P : FlagEquation B V)
    {g : Vec d → B.X} (hg : B.M.Plot g) {F : Vec d → Mat r}
    (hF : HorizontalFrame V.label (V.H (g 0) ∘ g) F) :
    (flagDerivative V.label F).ker = ((residue P.col).comp
      (fderiv ℂ (P.F (g 0) ∘ g) 0).toLinearMap).ker := by
  let A := P.F (g 0) ∘ g
  let I := P.I (g 0)
  let C := (I.comp (columnMap P.col)).toContinuousLinearMap
  let u := FlagLine.generator V.label ∘ F
  let w := C ∘ A
  have ha : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hF.analytic i)
  have hu : AnalyticAt ℂ u 0 := (FlagLine.analyticAt V.label _).comp ha
  have hA : AnalyticAt ℂ A 0 := (P.system.equation g hg).1
  have hw : AnalyticAt ℂ w 0 := (C.analyticAt _).comp hA
  have h₀ : A 0 = 1 := P.system.origin _
  have hi : Function.Injective I := Function.LeftInverse.injective
    (fun a => DFunLike.congr_fun (P.left (g 0)) a : Function.LeftInverse (P.R (g 0)) I)
  have he : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, c ≠ 0 ∧ w t = c • u t := by
    filter_upwards [P.column hg,hF.flags,hg.eventually_of_near (V.openPatch _ _ (V.covers _))]
      with t ht hs hy
    obtain ⟨b,hb,hb'⟩ := ht
    obtain ⟨a,ha,ha'⟩ := FlagLine.proportional V.label hs.1 (V.polarized _ _ hy).basis hs.2
    have hh : b • w t = a • u t := hb'.symm.trans ha'
    exact ⟨b⁻¹*a,mul_ne_zero (inv_ne_zero hb) ha,by rw [←smul_smul,←hh,inv_smul_smul₀ hb]⟩
  have hh := hF.flags.self_of_nhds.1
  ext v
  change flagDerivative V.label F v = 0 ↔ residue P.col (fderiv ℂ A 0 v) = 0
  rw [←flag_stationary V.label ha hh,←residue_zero]
  change (∃ c : ℂ, fderiv ℂ u 0 v = c • u 0) ↔ _
  rw [←proportional_stationary hw hu (FlagLine.ne_zero V.label hh) he,
    show fderiv ℂ w 0 = C.comp (fderiv ℂ A 0) from (C.hasFDerivAt.comp 0 hA.differentiableAt.hasFDerivAt).fderiv]
  change (∃ c : ℂ, I (columnMap P.col (fderiv ℂ A 0 v)) = c • I (columnMap P.col (A 0))) ↔ _
  simp only [h₀,←map_smul,hi.eq_iff]

private theorem open_of_images {V : Variation B.M r} (P : FlagEquation B V)
    {D : B.X → Fin d → Mat P.m} (hD : RegularColumns B D)
    (hIm : Images B P.F d (columnSpan D)) (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    ∃ U : Set B.X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, V.SubmersivePeriodAt x := by
  let E := fun x i => residue P.col (D x i)
  have hE : RegularColumns B E := by
    intro k i j
    change Scalar B (fun x => if i = P.col then 0 else D x k i P.col)
    by_cases hi : i = P.col
    · simp only [hi,↓reduceIte]; exact Scalar.const B 0
    simp only [hi,↓reduceIte]; exact hD k i P.col
  let R := fun x => finrank ℂ (columnSpan E x)
  have ht (x : B.X) : ∃ (Q : B.M.LocalPlot univ x d) (F : Vec d → Mat r),
      HorizontalFrame V.label (V.H x ∘ Q.g) F ∧ flagRank V.label F = R x := by
    obtain ⟨Q,_,hq⟩ := hIm x
    have h₀ : (P.F x ∘ Q.g) 0 = 1 := by rw [Function.comp_apply,Q.center,P.system.origin]
    have hr : (fderiv ℂ (P.F x ∘ Q.g) 0).toLinearMap.range = columnSpan D x := by
      rw [hq.self_of_nhds,h₀,Q.center,LinearMap.mulLeft_one,Submodule.map_id]
    obtain ⟨F,hF⟩ := V.transversality (Q.g 0) _ _ Q.plot
      (Q.plot.eventually_of_near (V.openPatch _ _ (V.covers _)))
    have he := column_kernel P Q.plot hF
    rw [Q.center] at he hF
    let L := (residue P.col).comp (fderiv ℂ (P.F x ∘ Q.g) 0).toLinearMap
    have hl : L.range = columnSpan E x := by
      rw [show L = _ from rfl,LinearMap.range_comp,hr,columnSpan,Submodule.map_span,←range_comp]
      rfl
    have ha := (flagDerivative V.label F).finrank_range_add_finrank_ker
    have hb := L.finrank_range_add_finrank_ker
    rw [he] at ha
    rw [hl] at hb
    exact ⟨Q,F,hF,Nat.add_right_cancel (ha.trans hb.symm)⟩
  let U := {x | V.data.a (whole B.X) ≤ (R x : ℤ)}
  have ho : IsOpen U := by
    by_cases hz : V.data.a (whole B.X) ≤ 0
    · rw [show U = univ from eq_univ_of_forall fun _ => hz.trans (Int.natCast_nonneg _)]
      exact isOpen_univ
    have he : U = {x | R x ≤ (V.data.a (whole B.X) - 1).toNat}ᶜ := by
      ext x
      change V.data.a (whole B.X) ≤ (R x : ℤ) ↔ ¬ R x ≤ _
      omega
    rw [he]
    exact (hE.closed_rank_le _).isOpen_compl
  let z := Classical.arbitrary B.X
  obtain ⟨x,_,hx⟩ := V.exists_regularCM_near h (V.openPatch z z (V.covers z))
  obtain ⟨Q,F,hF,hr⟩ := ht x
  have hn : x ∈ U := h.trans_eq ((hx.2 _ Q x (V.covers _) F hF).symm.trans (congrArg Nat.cast hr))
  refine ⟨U,ho,⟨x,hn⟩,fun y hy => ?_⟩
  obtain ⟨S,H,hH,hs⟩ := ht y
  exact S.center ▸ V.submersivePeriodAt_of_plot S.plot (S.center.symm ▸ V.covers y) hH (by rw [hs]; exact hy)

/-- If the generic domain is filled, submersive points contain a
nonempty Zariski open, without a bound on the dimension of the fibers. -/
theorem exists_open_submersive (V : Variation B.M r) (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    ∃ U : Set B.X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, V.SubmersivePeriodAt x := by
  obtain ⟨P,⟨F⟩⟩ := exists_flagEquation V (whole B.X)
  obtain ⟨Q,D,hD,hI⟩ := F.system.patch_images (whole P.piece.B.X)
  let T := P.piece.refineOpen Q.piece
  let W := V.pullback T.regular
  have ha : W.data.a (whole T.B.X) = V.data.a (whole B.X) := by
    rw [(V.pullback_ranks T.regular B.smooth _).2,T.image_of_whole]
  have hp : W.data.p (whole T.B.X) = V.data.p (whole B.X) := by
    rw [V.pullback_period T.regular B.smooth _,T.image_of_whole]
  let G : FlagEquation T.B W := F.pullback Q.piece.regular
  obtain ⟨U,ho,hn,hs⟩ := open_of_images G hD hI (ha.trans_le (h.trans_eq hp.symm))
  refine ⟨T.val '' U,?_,hn.image _,?_⟩
  · obtain ⟨O,hO,he⟩ := T.embedding.isInducing.isOpen_iff.mp ho
    rw [←he,image_preimage_eq_inter_range,T.range_val]
    exact hO.inter (T.isOpen.inter isOpen_univ)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨d,L,H,hH,hr⟩ := hs x hx
  have h₀ : (T.val ∘ L.g) 0 = T.val x := congrArg T.val L.center
  exact h₀ ▸ V.submersivePeriodAt_of_plot (T.regular.preservesPlots L.plot) (h₀.symm ▸ V.covers (T.val x)) hH
    (hr.trans ha).ge

end
end ZilberPink.Coordinates.Variation
