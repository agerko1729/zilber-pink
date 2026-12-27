import ZilberPink.HodgeHeight.PairConstraints

/-!
# Two Lie constraints for a pair

The monodromy normalizer on weak optima has uniformly bounded
projector denominator. A second constraint lifts any bounded
Lie certificate on the partner with no increase in denominator.
-/

namespace ZilberPink.Coordinates.LinkCost
open Matrix EndHodge GradingProjector HodgeSum Dominant RationalAdvance TripleCut
open private integral_matrix integral_act from ZilberPink.MovingPeriods.Projectors
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) (x : B.X)
local notation "J" => Variation.directSum U.V V.V (U.weight.trans V.weight.symm)

def lifted (S : Submodule ℂ (Mat V.r)) : Submodule ℂ (Mat (U.r+V.r)) :=
  ((⊤ : Submodule ℂ (Mat U.r)).prod S).map (Transvection.blocks U.r V.r)

variable {S : Submodule ℂ (Mat V.r)}

private theorem in_lift (A : Mat U.r) {D : Mat V.r} (hd : D ∈ S) :
    block A D ∈ lifted U V S := ⟨(A,D),⟨Submodule.mem_top,hd⟩,rfl⟩

private theorem rational_lift (hr : RationalSpace S) : RationalSpace (lifted U V S) := by
  rintro σ _ ⟨⟨A,D⟩,⟨_,hd⟩,rfl⟩
  change (block A D).map σ.toRingHom ∈ _
  rw [block_map]
  exact in_lift U V _ (hr σ D hd)

private theorem closed_lift (hc : GradingLie.Closed S) : GradingLie.Closed (lifted U V S) := by
  rintro _ ⟨⟨A,D⟩,⟨_,hd⟩,rfl⟩ _ ⟨⟨C,E⟩,⟨_,he⟩,rfl⟩
  change block A D * block C E - block C E * block A D ∈ _
  rw [block_mul,block_mul,block_sub]
  exact in_lift U V _ (hc D hd E he)

/-- The projector need not be self-adjoint for the unweighted trace form. -/
private theorem dual_test (P : Projector (form (V.V.Q x)) (subspace S)) (T : Mat V.r) :
    ∃ R : Mat V.r, (∃ Z ∈ S, q V.V x * Z = R.transpose * q V.V x) ∧
      ∀ X, (act P X * T).trace = (X*R).trace := by
  let h := V.V.polarized x x (V.V.covers x)
  let F := q V.V x
  have hu : IsUnit F.det := h.form_unit
  let Y := F⁻¹ * (T.transpose * F)
  let Z := act P Y
  let R := (F*Z*F⁻¹).transpose
  have ht : F*Y = T.transpose * F := by
    change F * (F⁻¹ * _) = _
    rw [←mul_assoc,mul_nonsing_inv _ hu,one_mul]
  have hr : F*Z = R.transpose * F := by
    rw [show R.transpose = F*Z*F⁻¹ from transpose_transpose _,mul_assoc,nonsing_inv_mul _ hu,mul_one]
  let K := (form (V.V.Q x)).map (algebraMap ℚ ℂ)
  have he (A D : Mat V.r) (hd : F*A = D.transpose * F) : K.mulVec (pack A) = pack D.transpose := by
    rw [show K = action F from form_map h.nondegenerate]
    apply (unpackEquiv _).injective
    change unpack ((pair _ _).mulVec (pack A)) = unpack (pack D.transpose)
    rw [unpack_mulVec,unpack_pack,unpack_pack,hd,mul_assoc,mul_nonsing_inv _ hu,mul_one]
  have hp : K*P.val = P.val.transpose*K := P.adj
  refine ⟨R,⟨Z,act_mem P Y,hr⟩,fun X => ?_⟩
  rw [←pack_trace,←pack_trace,act,pack_unpack,←he Y T ht,←vecMul_transpose,←dotProduct_mulVec,
    mulVec_mulVec,←hp,←mulVec_mulVec,show P.val.mulVec (pack Y) = pack Z from (pack_unpack _).symm,he Z R hr]

private theorem lift_projection (P : Projector (form ((J).Q x)) (subspace (lifted U V S)))
    (Q : Projector (form (V.V.Q x)) (subspace S)) (X : Mat (U.r+V.r)) :
    act P X = block (first X) (act Q (second X)) := by
  have heq (T : Mat U.r) (R : Mat V.r) (Z : Mat V.r) (hz : Z ∈ S)
      (hr : q V.V x * Z = R.transpose * q V.V x) :
      (act P X * block T R).trace = (X * block T R).trace := by
    apply AdditiveCost.adjoint_trace ((J).polarized x x ((J).covers x))
    let F := q U.V x
    have hu : IsUnit F.det := (U.V.polarized x x (U.V.covers x)).form_unit
    let Y := F⁻¹ * (T.transpose * F)
    have ht : q U.V x * Y = T.transpose * q U.V x := by
      change F * (F⁻¹ * _) = _
      rw [←mul_assoc,mul_nonsing_inv _ hu,one_mul]
    refine ⟨block Y Z,in_lift U V Y hz,?_⟩
    change q (J) x * block Y Z = (block T R).transpose * q (J) x
    rw [show q (J) x = block (q U.V x) (q V.V x) from q_plus U V x,
      Transvection.transpose_blocks,block_mul,block_mul,ht,hr]
  obtain ⟨⟨A,D⟩,⟨_,hd⟩,he⟩ := act_mem P X
  change block A D = act P X at he
  refine he.symm.trans (congrArg₂ block ?_ ?_)
  · apply Matrix.ext_iff_trace_mul_right.mpr
    intro T
    have h := heq T 0 0 S.zero_mem (by simp)
    simpa only [←he,TripleCut.trace_block,first_block,second_block,mul_zero,trace_zero,add_zero] using h
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro T
  obtain ⟨R,⟨Z,hz,hr⟩,hR⟩ := dual_test V x Q T
  have hD : act Q D = D := by
    rw [act,Q.fixes _ (by rwa [mem_subspace,unpack_pack]),unpack_pack]
  rw [←hD,hR,hR]
  have h := heq 0 R Z hz hr
  simpa only [←he,TripleCut.trace_block,first_block,second_block,mul_zero,trace_zero,zero_add] using h

theorem bounded_lift {N : ℕ}
    (h : BoundedLie V.V.weight V.V.label (V.V.Q x) (V.V.H x x) S N) :
    BoundedLie (J).weight (J).label ((J).Q x) ((J).H x x) (lifted U V S) N := by
  obtain ⟨hr,hc,hg,Q,d,hd,he,hi⟩ := h
  have ha : GradingLie.fiber (U.plus V).V x ∈ lifted U V S := by
    rw [grade_plus]
    exact in_lift U V _ hg
  obtain ⟨P,_⟩ := exists_projector_lie ((J).polarized x x ((J).covers x)) (rational_lift U V hr) (closed_lift U V hc) ha
  refine ⟨rational_lift U V hr,closed_lift U V hc,ha,P,d,hd,he,integral_matrix fun X hX => ?_⟩
  rw [lift_projection U V x P Q X,block_smul]
  apply integral_block _ (integral_act hi (integral_second hX))
  intro i j
  obtain ⟨u,hu⟩ := integral_first hX i j
  refine ⟨d*u,?_⟩
  simp only [Int.cast_mul,hu,Matrix.smul_apply,smul_eq_mul]

def rightSpace : Submodule ℂ (Mat (U.r+V.r)) := lifted U V (V.V.pointLieSpace x)

theorem bounded_right {N : ℕ} (hN : lieDenominator (B := B) V.V (point x) ≤ N) :
    BoundedLie (J).weight (J).label ((J).Q x) ((J).H x x) (rightSpace U V x) N := by
  obtain ⟨d,hd,hi,he⟩ := (point_least V.V x (V.V.gradingProjector x)).1
  let g := V.V.markedGroup_rational (V.V.covers x)
  exact bounded_lift U V x ⟨GradingLie.rational_lie g,GradingLie.closed_lie g,
    grade_mem_lie _ _ _ (V.V.polarized x x (V.V.covers x)).basis,V.V.gradingProjector x,d,hd,he.le.trans hN,hi⟩

end
end ZilberPink.Coordinates.LinkCost

/-! ## Uniform cost of the monodromy normalizer on weak optima -/

namespace ZilberPink.Coordinates.LinkCost

open Set Matrix EndHodge GradingProjector HodgeSum Dominant HorizontalDimension
noncomputable section
variable {r : ℕ}

def normalSpace (H : Submodule ℂ (Mat r)) : Submodule ℂ (Mat r) where
  carrier := {T | ∀ X ∈ H, T*X-X*T ∈ H}
  zero_mem' := by intro X _;simp
  add_mem' := by
    intro A B ha hb X hx
    rw [add_mul,mul_add,add_sub_add_comm]
    exact H.add_mem (ha X hx) (hb X hx)
  smul_mem' := by
    intro c A ha X hx
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact H.smul_mem c (ha X hx)

theorem normal_eq {H : Submodule ℂ (Mat r)} (h : RationalSpace H) :
    normalSpace H = lieSpace (rational_normalizer h) :=
  Submodule.ext fun _ => lie_normalizer_iff.symm

theorem act_bracket (e : RationalChange r) (A B : Mat r) :
    e.act (A*B - B*A) = e.act A * e.act B - e.act B * e.act A := by
  rw [← e.act_mul,← e.act_mul]
  simp only [RationalChange.act,mul_sub,sub_mul]

private theorem normal_map (e : RationalChange r) {J K : Submodule ℂ (Mat r)}
    (h : e.act '' (J : Set (Mat r)) = K) :
    e.act '' (normalSpace J : Set (Mat r)) = normalSpace K := by
  have go (f : RationalChange r) {H L : Submodule ℂ (Mat r)}
      (hh : f.act '' (H : Set (Mat r)) = L) :
      MapsTo f.act (normalSpace H) (normalSpace L) := by
    intro T ht X hx
    obtain ⟨Y,hy,rfl⟩ := hh.ge hx
    rw [← act_bracket]
    exact hh.le ⟨_,ht Y hy,rfl⟩
  have he : e.reverse.act '' (K : Set (Mat r)) = J := by
    rw [← h, image_image]
    simp only [RationalChange.reverse_act,image_id']
  exact subset_antisymm (image_subset_iff.mpr (go e h))
    (fun X hx => ⟨_,go e.reverse he hx,e.act_reverse X⟩)

variable {B : ModelObj} (V : Variation B.M r)

private theorem normal_invariant :
    PathInvariant (B := B) V (fun x K => clears V x (normalSpace K)) :=
  ⟨fun γ _ _ he => (clears_invariant V).invariant γ (normal_map _ he)⟩

theorem generic_normal (x : B.X) : gen V x ≤ normalSpace (mon V x) := by
  unfold mon
  rw [normal_eq (GradingLie.rational_lie (V.rational_algebraicMonodromy x))]
  exact lieSpace_mono _ _ ((V.normalMonodromy_smooth B.smooth x).trans
    (V.rational_algebraicMonodromy x).groupNormalizer_le)

theorem uniform_normal {S : Set B.X} (hS : IsClosed S) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (A : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f),
      hf.imageClosure (whole A.X) ∈ optima (weakDefect (B := B) V) (inside S) →
      ∀ x : A.X, d ∈ clears (V.pullback hf) x (normalSpace (mon (V.pullback hf) x)) := by
  have h := normal_invariant (B := B) V
  obtain ⟨d,hd,hc⟩ := common_multiple (h.finite hS)
  refine ⟨d,hd,fun A f hf ho x => ?_⟩
  let W := V.pullback hf
  let R := normalSpace (mon W x)
  let T := clears V (f x) R
  have he : R = lieSpace (rational_normalizer (GradingLie.rational_lie (W.rational_algebraicMonodromy x))) :=
    normal_eq (GradingLie.rational_lie (W.rational_algebraicMonodromy x))
  have hp := W.polarized x x (W.covers x)
  have hr : RationalSpace R := he.symm ▸ GradingLie.rational_lie _
  have hcl : GradingLie.Closed R := he.symm ▸ GradingLie.closed_lie _
  have hg : GradingLie.fiber W x ∈ R :=
    generic_normal (B := A) W x (lieSpace_mono (W.markedGroup_rational (W.covers x))
      (W.rational_genericGroup A.smooth x) (pointGroup_le _ _ _ (W.rational_genericGroup A.smooth x) (W.torus_subset_genericGroup x))
      (grade_mem_lie _ _ _ hp.basis))
  obtain ⟨P,_⟩ := exists_projector_lie hp hr hcl hg
  obtain ⟨b,hb,hi⟩ := P.clears
  obtain ⟨b,⟨Q,hQ⟩,hb'⟩ := hc T ⟨_,ho,h.sample_eq hf rfl x⟩ ⟨b,⟨P,hi⟩,hb⟩
  exact ⟨Q,integral_of_dvd hb' hQ⟩

end
end ZilberPink.Coordinates.LinkCost

/-!
## Recovering the projection kernel from the monodromy normalizer

When the first system has full restricted monodromy, the
stationary part of the generic joint Lie algebra is supported
on the second block. This gives the bracket identity needed
to control the first kernel modulo the point flag.
-/

namespace ZilberPink.Coordinates.LinkCost

open Matrix Set EndHodge GradingProjector HodgeSum Dominant RationalAdvance TripleCut
noncomputable section
variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) (x : B.X)
local notation "J" => Variation.directSum U.V V.V (U.weight.trans V.weight.symm)
local notation "R" => MTQuotient.l (projRight U.r V.r)
local notation "P" => parabolicSpace (Variation.label J) (Variation.H J x x)

theorem left_bracket (hf : U.V.FullMonodromyLie B.smooth x)
    (A : Mat U.r) (ha : block A 0 ∈ normalSpace (mon (J) x))
    (T : Mat (U.r+V.r)) (ht : T ∈ gen (J) x) :
    T * block A 0 - block A 0 * T ∈ gen (J) x := by
  let M := block A (0 : Mat V.r)
  obtain ⟨Y,hy,S,hs,rfl⟩ := Submodule.mem_sup.mp ((gen_split (B := B) (J) x).le ht)
  have hs' : S = block 0 (R S) := (rest_right U.V V.V (U.weight.trans V.weight.symm) x hf hs).1
  have he : S * M = M * S := by
    rw [hs']
    simp only [M,block_mul,mul_zero,zero_mul]
  have hm : M*Y-Y*M ∈ mon (J) x := ha Y hy
  have ht' := (mon (J) x).neg_mem hm
  rw [neg_sub] at ht'
  change (Y+S)*M-M*(Y+S) ∈ _
  rw [add_mul,mul_add,he,add_sub_add_right_eq_sub]
  exact (J).lie_algebraicMonodromy_le B.smooth x ht'

private def leftSpace (r s : ℕ) : Submodule ℂ (Mat (r+s)) :=
  ((⊤ : Submodule ℂ (Mat r)).prod (⊥ : Submodule ℂ (Mat s))).map (Transvection.blocks r s)

private theorem left_mem {r s : ℕ} (A : Mat r) : block A 0 ∈ leftSpace r s :=
  ⟨(A,0),⟨Submodule.mem_top,Submodule.zero_mem _⟩,rfl⟩

private theorem left_parts {r s : ℕ} {X : Mat (r+s)} (hx : X ∈ leftSpace r s) :
    ∃ A, block A (0 : Mat s) = X := by
  obtain ⟨⟨A,D⟩,⟨_,hd⟩,rfl⟩ := hx
  exact ⟨A,congrArg (block A) (show D = 0 from hd).symm⟩

theorem intersection_le {C L : Submodule ℂ (Mat (U.r+V.r))}
    (hd : (J).pointLieSpace x ≤ C) (hl : C ≤ L) (hc : GradingLie.Closed C)
    (hk : C ⊓ (R).ker ≤ (J).pointLieSpace x ⊔ P)
    (hbr : ∀ A : Mat U.r, block A 0 ∈ L → ∀ T ∈ C, T*block A 0-block A 0*T ∈ C) :
    L ⊓ rightSpace U V x ≤ (J).pointLieSpace x ⊔ P := by
  let G := GradingLie.fiber (J) x
  let D := (J).pointLieSpace x
  let F := parabolicSpace (J).label ((J).H x x)
  let S := leftSpace U.r V.r
  have hb := ((J).polarized x x ((J).covers x)).basis
  have hg : G ∈ C := hd (grade_mem_lie _ _ _ hb)
  have hS (T : Mat (U.r+V.r)) (ht : T ∈ S) : GradeProjection.bracket G T ∈ S := by
    obtain ⟨A,rfl⟩ := left_parts ht
    change G*block A 0-block A 0*G ∈ S
    rw [show G = block _ _ from grade_plus U V x,block_mul,block_mul,block_sub,mul_zero,zero_mul,sub_self]
    exact left_mem _
  have hit {T : Mat (U.r+V.r)} (ht : T ∈ L) (ht' : T ∈ S) : T ∈ D ⊔ F := by
    have hgc : GradeProjection.bracket G T ∈ C := by
      obtain ⟨A,rfl⟩ := left_parts ht'
      exact hbr A ht G hg
    let X := GradeProjection.off (J).weight (J).label ((J).H x x) T
    have hx : X ∈ C := GradeProjection.off_mem_of_bracket_mem hb (hc G hg) hgc
    have hs : X ∈ S := GradeProjection.off_mem_of_bracket_mem hb hS (hS T ht')
    obtain ⟨A,ha⟩ := left_parts hs
    have hR : R X = 0 := by rw [← ha];exact second_block A 0
    have htX : T-X ∈ F := GradeProjection.sub_off_mem_parabolic _ _ hb T
    have he := (D ⊔ F).add_mem ((show F ≤ D ⊔ F from le_sup_right) htX) (hk ⟨hx,hR⟩)
    rwa [sub_add_cancel] at he
  intro X hX
  obtain ⟨⟨A,T⟩,⟨_,ht⟩,he⟩ := hX.2
  change block A T = X at he
  obtain ⟨Y,hy⟩ := PairGain.lift_right U V x ht
  have hs : X - block Y T ∈ S := by rw [← he,block_sub,sub_self];exact left_mem _
  have he' := (D ⊔ F).add_mem (hit (L.sub_mem hX.1 (hl (hd hy))) hs)
    ((show D ≤ D ⊔ F from le_sup_left) hy)
  rwa [sub_add_cancel] at he'

end
end ZilberPink.Coordinates.LinkCost
