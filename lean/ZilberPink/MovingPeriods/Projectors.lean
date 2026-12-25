import ZilberPink.MovingPeriods.WeakOptima
import ZilberPink.BKUJointBlocks
import ZilberPink.DriftLieProjection
import ZilberPink.ClosedFamilyContinuityTrace
import ZilberPink.RationalAdvanceMax

/-!
# Denominators for the projector of a direct sum

On a joint weak optimum with full restricted monodromy in the
first summand, bound the joint denominator by a constant times
the denominator in the second summand.
-/

namespace ZilberPink.Coordinates.Dominant
open Set Function Matrix HodgeSum HorizontalDimension
noncomputable section
variable {A B : ModelObj} {r s : ℕ}
local notation "R" => MTQuotient.l (projRight r s)

theorem right_entry (X : Mat (r+s)) (i j : Fin s) :
    R X i j = X (Fin.natAdd r i) (Fin.natAdd r j) := by
  simp [MTQuotient.l_apply,projRight,MTQuotient.byIndex,Matrix.mul_apply]

theorem right_trace (X : Mat (r+s)) (T : Mat s) :
    (X * block (0 : Mat r) T).trace = (R X * T).trace := by
  change (∑ i, (X * block (0 : Mat r) T) i i) = ∑ i, (R X * T) i i
  simp [Matrix.mul_apply,Fin.sum_univ_add,right_entry]

private theorem right_sandwich (K L : Mat r) (U V : Mat s) (X : Mat (r+s)) :
    R (block K U * X * block L V) = U * R X * V := by
  ext i j
  simp [right_entry,Matrix.mul_apply,Fin.sum_univ_add]

variable (V : Variation B.M r) (W : Variation B.M s) (hw : V.weight = W.weight)
local notation "U" => V.directSum W hw

private theorem right_invariant : PathInvariant (B:=B) (U) (fun x J => clears W x (J.map R)) := by
  constructor
  intro x y γ J K he
  have h (X : Mat (r+s)) : R (((U).transportChange γ).act X) = (W.transportChange γ).act (R X) := by
    unfold RationalChange.act
    rw [←Variation.transportChange_symm_l,←Variation.transportChange_symm_l,
      V.directSum_transport W hw,V.directSum_transport W hw]
    exact right_sandwich ..
  apply (clears_invariant W).invariant γ
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨_,⟨X,hx,rfl⟩,rfl⟩
    exact ⟨_,he.le ⟨X,hx,rfl⟩,h X⟩
  rintro _ ⟨Y,hy,rfl⟩
  obtain ⟨X,hx,rfl⟩ := he.ge hy
  exact ⟨_,⟨X,hx,rfl⟩,(h X).symm⟩

theorem uniform_right_denominator {S : Set B.X} (hS : IsClosed S) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (A : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f),
      hf.imageClosure (whole A.X) ∈ optima (weakDefect (B:=B) (U)) (inside S) →
      ∀ x : A.X, d ∈ clears (W.pullback hf) x (mon (W.pullback hf) x) := by
  have h := right_invariant (B:=B) V W hw
  obtain ⟨d,hd,hc⟩ := common_multiple (h.finite hS)
  refine ⟨d,hd,fun A f hf ho x => ?_⟩
  let T := clears W (f x) (mon (W.pullback hf) x)
  have ht : ∃ b ∈ T, b ≠ 0 := by
    obtain ⟨P⟩ := mon_projector (D:=A) (W.pullback hf) x
    obtain ⟨b,hb,hi⟩ := P.clears
    exact ⟨b,⟨P,hi⟩,hb⟩
  have he : (mon ((U).pullback hf) x).map R = mon (W.pullback hf) x :=
    ((V.pullback hf).monodromy_projections (W.pullback hf) x hw).2
  obtain ⟨b,⟨P,hP⟩,hb⟩ := hc T ⟨_,ho,(h.sample_eq hf rfl x).trans (congrArg (clears W (f x)) he)⟩ ht
  exact ⟨P,integral_of_dvd hb hP⟩

end
end ZilberPink.Coordinates.Dominant

namespace ZilberPink.Coordinates.Dominant
open Set Function Matrix EndHodge GradingProjector
noncomputable section
variable {B : ModelObj} {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {S : Submodule ℂ (Mat r)}

def act (P : Projector (form Q) (subspace S)) (X : Mat r) := unpack (P.val.mulVec (pack X))

theorem act_mem (P : Projector (form Q) (subspace S)) (X : Mat r) : act P X ∈ S :=
  P.lands _

private theorem mon_trace (V : Variation B.M r) (x : B.X)
    (P : Projector (form (V.Q x)) (subspace (mon V x))) (X : Mat r) {T : Mat r}
    (ht : T ∈ mon V x) : (act P X * T).trace = (X*T).trace := by
  let h := V.polarized x x (V.covers x)
  have he : (V.Q x).map (algebraMap ℚ ℂ) * (-T) = T.transpose * (V.Q x).map (algebraMap ℚ ℂ) := by
    rw [mul_neg]
    have hg : V.algebraicMonodromy x ⊆ formIsometries (V.Q x) := by
      apply matrixClosure_le _ (rational_formIsometries _)
      rintro _ ⟨γ,rfl⟩
      exact ⟨(V.transportChange γ).det_left_ne_zero,(pairing_isometry_iff _ _ _).mp (V.transportChange_isometry γ)⟩
    exact (lie_formIsometries (lieSpace_mono (V.rational_algebraicMonodromy x) (rational_formIsometries _) hg ht)).symm
  let K := (form (V.Q x)).map (algebraMap ℚ ℂ)
  have hh : K.mulVec (pack (-T)) = pack T.transpose := by
    rw [show K = action ((V.Q x).map (algebraMap ℚ ℂ)) from form_map h.nondegenerate]
    apply (unpackEquiv r).injective
    change unpack ((pair _ _).mulVec (pack (-T))) = unpack (pack T.transpose)
    rw [unpack_mulVec,unpack_pack,unpack_pack,he,mul_assoc,mul_nonsing_inv _ h.form_unit,mul_one]
  have hp : K*P.val = P.val.transpose*K := P.adj
  have hu : P.val.mulVec (pack (-T)) = pack (-T) := P.fixes _ (by simpa using (mon V x).neg_mem ht)
  rw [←pack_trace,←pack_trace,act,pack_unpack,←hh,←vecMul_transpose,←dotProduct_mulVec,
    mulVec_mulVec,←hp,←mulVec_mulVec,hu]

variable (V : Variation B.M r) (x : B.X)

def gen (V : Variation B.M r) (x : B.X) := lieSpace (V.rational_genericGroup B.smooth x)

theorem gen_eq (hg : V.dimPointLie x = V.data.g (whole B.X)) : gen V x = V.pointLieSpace x :=
  SetLike.coe_injective (congrArg lie (V.genericGroup_eq_of_max B.smooth hg))

def rest := gen V x ⊓ V.monodromyCentralizer x

theorem gen_split : gen V x = mon V x ⊔ rest V x :=
  V.generic_lie_eq_monodromy_sup_centralizer x

private theorem orthogonal {T U : Mat r} (ht : T ∈ mon V x) (hu : U ∈ rest V x) :
    (T*U).trace = 0 := by
  apply ClosedFamily.derived_trace (fun _ hy => (hu.2 _ hy).symm.eq)
  rwa [V.algebraicMonodromy_perfect B.smooth x (B.M.fixedPart B.smooth)]

variable (hg : V.dimPointLie x = V.data.g (whole B.X))
    (P : Projector (form (V.Q x)) (subspace (V.pointLieSpace x)))
    (R : Projector (form (V.Q x)) (subspace (mon V x)))

include hg in
theorem remainder (X : Mat r) :
    act P X - act R X ∈ rest V x ∧
      ∀ T ∈ rest V x, ((act P X - act R X)*T).trace = (X*T).trace := by
  have hp (T : Mat r) (ht : T ∈ gen V x) : (act P X*T).trace = (X*T).trace :=
    projectLie_trace (V.polarized x x (V.covers x)) P X ((gen_eq V x hg).le ht)
  have hle : mon V x ≤ gen V x := V.lie_algebraicMonodromy_le B.smooth x
  let Y := act P X - act R X
  have hY : Y ∈ gen V x :=
    (gen V x).sub_mem ((gen_eq V x hg).ge (act_mem P X)) (hle (act_mem R X))
  refine ⟨?_, fun T ht => ?_⟩
  · obtain ⟨U,hu,T,ht,h⟩ := Submodule.mem_sup.mp ((gen_split V x).le hY)
    have hzero : U = 0 := by
      refine Matrix.ext_iff_trace_mul_right.mpr fun Z => ?_
      have hz := act_mem R Z
      rw [zero_mul,trace_zero,trace_mul_comm,← mon_trace V x R Z hu,
        show U = Y - T from eq_sub_iff_add_eq.mpr h,mul_sub,trace_sub,orthogonal V x hz ht,sub_zero,
        trace_mul_comm,show Y = _ from rfl,sub_mul,trace_sub,hp _ (hle hz),mon_trace V x R X hz,sub_self]
    rw [hzero, zero_add] at h
    exact (show Y ∈ rest V x from h ▸ ht)
  · rw [sub_mul,trace_sub,hp _ ht.1,orthogonal V x (act_mem R X) ht,sub_zero]

include hg P in
theorem rest_ext {Y Z : Mat r} (hy : Y ∈ rest V x) (hz : Z ∈ rest V x)
    (he : ∀ T ∈ rest V x, (Y*T).trace = (Z*T).trace) : Y = Z := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun X => ?_
  have h (T : Mat r) (ht : T ∈ rest V x) : (T*X).trace = (T*act P X).trace := by
    rw [trace_mul_comm T, trace_mul_comm T]
    exact (projectLie_trace (V.polarized x x (V.covers x)) P X ((gen_eq V x hg).le ht.1)).symm
  rw [h Y hy,h Z hz]
  obtain ⟨A,ha,T,ht,hh⟩ := Submodule.mem_sup.mp ((gen_split V x).le ((gen_eq V x hg).ge (act_mem P X)))
  rw [←hh,mul_add,mul_add,trace_add,trace_add,he T ht,trace_mul_comm Y A,trace_mul_comm Z A,
    orthogonal V x ha hy,orthogonal V x ha hz]

end
end ZilberPink.Coordinates.Dominant

namespace ZilberPink.Coordinates.Dominant
open Set Function Matrix EndHodge GradingProjector HodgeSum JointCentralizer
noncomputable section
variable {B : ModelObj} {r s : ℕ} (V : Variation B.M r) (W : Variation B.M s)
    (hw : V.weight = W.weight) (x : B.X)
local notation "R" => MTQuotient.l (projRight r s)
local notation "L" => MTQuotient.l (projLeft r s)
local notation "U" => V.directSum W hw

theorem right_max (hx : (U).dimPointLie x = (U).data.g (whole B.X)) :
    W.dimPointLie x = W.data.g (whole B.X) := by
  have h := (V.directSum_quotient_right W hw).increment B.smooth (le_whole (point x))
  rw [Variation.domain_point,Variation.domain_point,
    (U).orbit_of_max_group_smooth B.smooth (mem_univ x) hx] at h
  have h' := (W.domain_isGreatest (whole B.X)).2 ⟨x,mem_univ x,rfl⟩
  exact W.group_of_max_orbit_smooth B.smooth (mem_univ x) (by omega)

variable (hv : V.FullMonodromyLie B.smooth x)

include hv in
theorem rest_right {X : Mat (r+s)} (hx : X ∈ rest (U) x) :
    X = block 0 (R X) ∧ R X ∈ rest W x := by
  have hb := generic_blocks V W hw x
  obtain ⟨hl,hr⟩ := centralizer_maps V W hw x hb ((U).lie_algebraicMonodromy_le B.smooth x)
  rw [(V.generic_projections W x hw).1, ←hv] at hl
  rw [(V.generic_projections W x hw).2] at hr
  have hz := hl (Submodule.mem_map_of_mem hx)
  have hk : L X = 0 := Submodule.disjoint_def.mp
    (V.disjoint_monodromyCentralizer x B.smooth (B.M.fixedPart B.smooth)) _ hz.1 hz.2
  exact ⟨(hb X hx.1).trans (congrArg (fun K => block K _) hk), hr (Submodule.mem_map_of_mem hx)⟩

include hv in
theorem rest_block {T : Mat s} (ht : T ∈ rest W x) : block 0 T ∈ rest (U) x := by
  obtain ⟨X,hX,he⟩ := (V.generic_projections W x hw).2.ge ht.1
  obtain ⟨A,ha,D,hd,rfl⟩ := Submodule.mem_sup.mp ((gen_split (U) x).le hX)
  obtain ⟨hd',hr⟩ := rest_right V W hw x hv hd
  rw [map_add] at he
  have hm := (V.monodromy_projections W x hw).2.le (Submodule.mem_map_of_mem ha)
  have hc : R A ∈ W.monodromyCentralizer x := by
    rw [show R A = T-R D from eq_sub_iff_add_eq.mpr he]
    exact (W.monodromyCentralizer x).sub_mem ht.2 hr.2
  have hz : R A = 0 := Submodule.disjoint_def.mp
    (W.disjoint_monodromyCentralizer x B.smooth (B.M.fixedPart B.smooth)) _ hm hc
  rw [hz,zero_add] at he
  rwa [hd',he] at hd

include hv in
/-- With the first summand fully moving the stationary part of the joint
projector acts in the second block alone. -/
theorem projector_formula (hg : (U).dimPointLie x = (U).data.g (whole B.X))
    (P : Projector (form ((U).Q x)) (subspace ((U).pointLieSpace x)))
    (Q : Projector (form ((U).Q x)) (subspace (mon (U) x)))
    (S : Projector (form (W.Q x)) (subspace (W.pointLieSpace x)))
    (T : Projector (form (W.Q x)) (subspace (mon W x)))
    (X : Mat (r+s)) :
    act P X = act Q X + block (0 : Mat r) (act S (R X) - act T (R X)) := by
  have hg' := right_max V W hw x hg
  obtain ⟨hy,he⟩ := remainder (U) x hg P Q X
  obtain ⟨hz,hf⟩ := remainder W x hg' S T (R X)
  obtain ⟨hb,hr⟩ := rest_right V W hw x hv hy
  have ha : R (act P X - act Q X) = act S (R X) - act T (R X) := by
    refine rest_ext W x hg' S hr hz fun A hA => ?_
    rw [←right_trace, he _ (rest_block V W hw x hv hA), right_trace, hf _ hA]
  rw [ha] at hb
  exact sub_eq_iff_eq_add'.mp hb

end
end ZilberPink.Coordinates.Dominant

namespace ZilberPink.Coordinates.Dominant
open Set Function Matrix EndHodge GradingProjector HodgeSum RationalAdvance
noncomputable section
variable {r s : ℕ} {Q : Matrix (Fin r) (Fin r) ℚ} {S : Submodule ℂ (Mat r)}
  {P : Projector (form Q) (subspace S)} {d : ℤ}

private abbrev index (i j : Fin r) := finProdFinEquiv (i,j)

private def ints := (Int.castRingHom ℂ).range

private theorem integral_act (hp : FixedSpan.Integral ((d:ℂ) • P.val)) {X : Mat r}
    (hx : FixedSpan.Integral X) : FixedSpan.Integral ((d:ℂ) • act P X) := by
  intro i j
  change (d:ℂ) * (∑ k, P.val (index i j) k * pack X k) ∈ ints
  rw [Finset.mul_sum]
  refine ints.sum_mem fun k _ => ?_
  rw [←mul_assoc]
  exact ints.mul_mem (hp _ _) (hx _ _)

private theorem integral_matrix
    (h : ∀ X : Mat r, FixedSpan.Integral X → FixedSpan.Integral ((d:ℂ) • act P X)) :
    FixedSpan.Integral ((d:ℂ) • P.val) := by
  intro i j
  obtain ⟨l,k,rfl⟩ := exists_index i
  let v : Vec (r*r) := Pi.single j 1
  have hv : FixedSpan.Integral (unpack v) := by
    intro a b
    change v (index a b) ∈ ints
    unfold v
    rw [Pi.single_apply]
    split_ifs
    · exact ints.one_mem
    exact ints.zero_mem
  have he := h _ hv l k
  change (d:ℂ) * (P.val.mulVec (pack (unpack v))) (index l k) ∈ ints at he
  rw [pack_unpack] at he
  simpa [v,Matrix.mulVec,dotProduct,Pi.single_apply] using he

variable {B : ModelObj} (V : Variation B.M r) (W : Variation B.M s)
    (hw : V.weight = W.weight) (x : B.X)
local notation "R" => MTQuotient.l (projRight r s)
local notation "U" => V.directSum W hw

theorem clears_joint (hv : V.FullMonodromyLie B.smooth x)
    (hg : (U).dimPointLie x = (U).data.g (whole B.X))
    {d b t : ℤ} (hd : d ∈ clears (U) x (mon (U) x))
    (hb : b ∈ clears W x (mon W x)) (ht : t ∈ clears W x (W.pointLieSpace x)) :
    d*b*t ∈ clears (U) x ((U).pointLieSpace x) := by
  obtain ⟨Q,hQ⟩ := hd
  obtain ⟨T,hT⟩ := hb
  obtain ⟨S,hS⟩ := ht
  let P := (U).gradingProjector x
  let e := d*b*t
  refine ⟨P,integral_matrix fun X hx => ?_⟩
  have hx' : FixedSpan.Integral (R X) := by
    intro i j
    rw [right_entry]
    exact hx _ _
  have hq := integral_act (integral_of_dvd (show d ∣ e from dvd_mul_of_dvd_left (dvd_mul_right ..) _) hQ) hx
  have ht' := integral_act (integral_of_dvd (show b ∣ e from dvd_mul_of_dvd_left (dvd_mul_left ..) _) hT) hx'
  have hs := integral_act (integral_of_dvd (show t ∣ e from dvd_mul_left ..) hS) hx'
  rw [projector_formula V W hw x hv hg P Q S T X,smul_add]
  intro i j
  change _ + (e:ℂ) * block (0 : Mat r) (act S (R X) - act T (R X)) i j ∈ ints
  apply ints.add_mem (hq _ _)
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [block_ll,block_lr,block_rl,block_rr,Matrix.zero_apply,mul_zero,Matrix.sub_apply,mul_sub]
  · exact ints.zero_mem
  · exact ints.zero_mem
  · exact ints.zero_mem
  · exact ints.sub_mem (hs _ _) (ht' _ _)


open HorizontalDimension

/-- On weak optima where the first summand has full restricted monodromy,
the joint Lie denominator is bounded linearly by that of the second summand. -/
theorem linear_bound {S : Set B.X} (hs : IsClosed S) :
    ∃ C : ℕ, ∀ Z ∈ optima (weakDefect (B:=B) (U)) (inside S), V.RestrictedFull Z →
      lieDenominator (B:=B) (U) Z ≤ C * lieDenominator (B:=B) W Z := by
  obtain ⟨d,hd,h₁⟩ := uniform_monodromy_denominator (B:=B) (U) hs
  obtain ⟨b,hb,h₂⟩ := uniform_right_denominator (B:=B) V W hw hs
  refine ⟨(d*b).natAbs,fun Z hz hfull => ?_⟩
  let A := AnchorSpread.piece B Z
  let L := V.pullback A.regular
  let K := W.pullback A.regular
  let J := L.directSum K hw
  obtain ⟨y,_,hy⟩ := (J.group_isGreatest (whole A.B.X)).1
  have hy' : A.val y ∈ (Z : Set B.X) := (A.range_val.subset (mem_range_self y)).2
  have hg : (U).dimPointLie (A.val y) = (U).data.g Z := by
    have h := ((U).pullback_ranks A.regular B.smooth (whole A.B.X)).1
    rw [A.image_of_whole] at h
    exact hy.trans h
  have hg' : W.dimPointLie (A.val y) = W.data.g Z := by
    have h := (W.pullback_ranks A.regular B.smooth (whole A.B.X)).1
    rw [A.image_of_whole] at h
    exact (right_max (B:=A.B) L K hw y hy).trans h
  let P := W.gradingProjector (A.val y)
  obtain ⟨t,ht,hi,he⟩ := (least_at_max W hy' hg' P).1
  have hz' : A.regular.imageClosure (whole A.B.X) ∈ optima (weakDefect (B:=B) (U)) (inside S) :=
    A.image_of_whole.symm ▸ hz
  obtain ⟨F,hF⟩ := clears_joint (B:=A.B) L K hw y
    ((V.restrictedFull_iff A.regular A.image_of_whole y).mp hfull) hy
    (h₁ A.B A.regular hz' y) (h₂ A.B A.regular hz' y) ⟨P,hi⟩
  exact lieDenominator_le (U) ⟨A.val y,hy',hg,F,d*b*t,mul_ne_zero (mul_ne_zero hd hb) ht,hF,
    by rw [Int.natAbs_mul,he]⟩

end
end ZilberPink.Coordinates.Dominant
