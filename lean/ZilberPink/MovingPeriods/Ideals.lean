import ZilberPink.FilteredLie.Gluing
import ZilberPink.ModelConjugation.Factors
import ZilberPink.ModelConjugation.Ideals
import ZilberPink.RationalCurves.SmallDomains
import ZilberPink.SpinDimensionVisible

/-!
# Restriction of a monodromy orbit bound on rational ideals

A rationally simple ideal in the smaller Lie algebra projects
injectively along the centralizer of some ambient ideal.
Both ideals and that centralizer are stable under the grading.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Module
open private central rational_central from ZilberPink.ModelConjugation.Ideals
noncomputable section
variable {A B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
    {J I : Submodule ℂ (Mat r)}
local notation "N" => lieSpace (V.rational_algebraicMonodromy z)

private theorem central_is_ideal (h : SmallIdeal (B := B) V z J) :
    ∀ X ∈ N, ∀ T ∈ N ⊓ central J, X*T - T*X ∈ N ⊓ central J := by
  intro X hX T hT
  refine ⟨(V.rational_algebraicMonodromy z).commutator_mem_lie hX hT.1,fun W hW => ?_⟩
  obtain ⟨Y,hY,hc⟩ := V.ideal_split z h.sub h.bracket hX
  have he : X*T - T*X = (X-Y)*T - T*(X-Y) := by
    rw [sub_mul,mul_sub,(hT.2 Y hY).eq,sub_sub_sub_cancel_right]
  rw [he]
  exact ((hc W hW).mul_right (hT.2 W hW)).sub_right ((hT.2 W hW).mul_right (hc W hW))

private theorem independent_ideal (h : SmallIdeals (B := B) V z)
    (hr : RationalSpace I) (hm : I ≤ N) (hb : ∀ X ∈ I, ∀ T ∈ I, X*T - T*X ∈ I)
    (hn : I ≠ ⊥) (hs : NoProperRationalIdeal I) :
    ∃ J, SmallIdeal (B := B) V z J ∧ I ⊓ (N ⊓ central J) = ⊥ := by
  obtain ⟨n,J,hJ,he⟩ := h
  by_contra hh
  have hk (i : Fin n) : I ≤ central (J i) := by
    let C := I ⊓ (N ⊓ central (J i))
    have hC : RationalSpace C := fun σ X hX =>
      ⟨hr σ X hX.1,hm (hr σ X hX.1),rational_central (hJ i).rational σ X hX.2.2⟩
    have hL : ∀ X ∈ I, ∀ T ∈ C, X*T - T*X ∈ C := fun X hX T hT =>
      ⟨hb X hX T hT.1,central_is_ideal (hJ i) X (hm hX) T hT.2⟩
    rcases hs C hC inf_le_left hL with h₀ | hi
    · exact (hh ⟨_,hJ i,h₀⟩).elim
    exact hi.ge.trans (inf_le_right.trans inf_le_right)
  apply hn
  refine bot_unique fun X hX => ?_
  have hc : N ≤ central I := by
    rw [←he]
    exact iSup_le fun i Y hY T hT => (hk i hT Y hY).symm
  have hc' : X ∈ V.monodromyCentralizer z := fun Y hY => (hc hY X hX).symm
  exact Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z B.smooth (B.M.fixedPart B.smooth))
    X (hm hX) hc'

theorem SmallIdeals.pullback (h : SmallIdeals (B := B) V z) {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (x : A.X) : SmallIdeals (B := A) (V.pullback hf) x := by
  let W := V.pullback hf
  let M := lieSpace (V.rational_algebraicMonodromy (f x))
  refine SmallIdeals.of_simple W x fun I hr hi hb hn hs => ?_
  have hm : I ≤ M := hi.trans (V.lie_monodromy_pullback_le hf x)
  obtain ⟨J,hJ,hIJ⟩ := independent_ideal (h.at_point (f x)) hr hm (fun X hX => hb X (hi hX)) hn hs
  let C := M ⊓ central J
  have hC : RationalSpace C := fun σ X hX =>
    ⟨GradingLie.rational_lie _ σ X hX.1,rational_central hJ.rational σ X hX.2⟩
  obtain ⟨L⟩ := exists_weights V.label
  let p := negative V.weight (V.H (f x) (f x)) L
  have hp := (V.polarized (f x) (f x) (V.covers _)).basis
  have hnorm (K : Submodule ℂ (Mat r))
      (hg : W.genericGroup x ⊆ normalizer K) : K.map p ≤ K := by
    rintro _ ⟨X,hX,rfl⟩
    unfold p
    rw [negative_apply]
    apply K.sum_mem
    intro k _
    apply K.smul_mem
    change torusOperator V.weight V.label (V.H (f x) (f x)) (L.z k) * X *
      torusOperator V.weight V.label (V.H (f x) (f x)) (L.z k)⁻¹ ∈ K
    rw [←torusOperator_inverse _ _ hp (L.valid k)]
    exact (hg (W.torus_subset_genericGroup x (torusOperator_mem _ _ _ hp (L.valid k)))).2 X hX
  have hI := hnorm I (generic_normalizes_ideal (B := A) hr hi hb)
  have hG : W.genericGroup x ⊆ V.genericGroup (f x) := V.pullback_genericGroup_le hf x
  have hC' := hnorm C (hG.trans (generic_normalizes_ideal (B := B) hC inf_le_left (central_is_ideal hJ)))
  have hi' : I.map p ⊔ C ≤ J.map p ⊔ C := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨Y,hY,hZ⟩ := V.ideal_split (f x) hJ.sub hJ.bracket (hm hX)
    have hZ' : X-Y ∈ C := ⟨M.sub_mem (hm hX) (hJ.sub hY),hZ⟩
    rw [←sub_add_cancel X Y,map_add]
    exact (J.map p ⊔ C).add_mem (Submodule.mem_sup_right (hC' ⟨_,hZ',rfl⟩))
      (Submodule.mem_sup_left ⟨_,hY,rfl⟩)
  have hh := Submodule.finrank_mono hi'
  have hl := Submodule.finrank_sup_add_finrank_inf_eq (I.map p) C
  have hu := Submodule.finrank_sup_add_finrank_inf_eq (J.map p) C
  have hz : I.map p ⊓ C = ⊥ := bot_unique ((inf_le_inf_right C hI).trans_eq hIJ)
  rw [hz,finrank_bot] at hl
  have h₁ := Filtered.map_add_kernel p I
  have h₂ := Filtered.map_add_kernel p J
  rw [show p.ker = _ from negative_ker L hp] at h₁ h₂
  have hx := hJ.rank_le
  change Filtered.rank (parabolicSpace V.label (V.H (f x) (f x))) I ≤ 1
  unfold Filtered.rank at hx ⊢
  omega

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Visibility of complex monodromy ideals

The moving adjoint carries the induced filtration on the monodromy Lie
algebra. An ideal preserving the original filtration therefore acts by
operators preserving the moving filtration and lies in the flat ideal.
Unipotent generation makes that ideal zero, even over the complex numbers.
-/

namespace ZilberPink.Coordinates.Variation.UnipotentGenerators
open Matrix
open private ad_parabolic_of_step_zero from ZilberPink.SpinDimensionVisible
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
local notation "N" => lieSpace (V.rational_algebraicMonodromy z)

theorem parabolic_ideal (hu : V.UnipotentGenerators z) {J : Submodule ℂ (Mat r)}
    (hle : J ≤ N) (hi : ∀ X ∈ N, ∀ T ∈ J, X*T - T*X ∈ J)
    (hp : J ≤ parabolicSpace V.label (V.H z z)) : J = ⊥ := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  have he (T : Mat r) : T ∈ D.movingLie ℂ ↔ T ∈ N := by
    rw [D.movingLie_complex]
    rfl
  let I : LieIdeal ℂ (D.movingLie ℂ) := {
    toSubmodule := J.comap (D.movingLie ℂ).toSubmodule.subtype
    lie_mem := fun {X T} hT => hi X.val ((he _).mp X.property) T.val hT }
  let W := (V.based B.smooth z).endomorphisms
  have hF : W.H z z = EndHodge.action (V.H z z) := by
    change EndHodge.action ((V.based B.smooth z).H z z) = _
    rw [V.based_H, V.referenceTransport_self, RationalChange.one_l, one_mul]
  have h : I ≤ D.flatIdeal := by
    apply (D.le_flatIdeal_iff I).mpr
    intro v hv
    refine D.ideal_piece_zero I ?_ hv
    intro x hx
    apply ad_parabolic_of_step_zero (A := B) D (W.covers z)
    apply (WeightZeroMap.injective_step_iff (D.moving.compatible z z (W.covers z))
      (D.moving.basis z z (W.covers z)) (W.polarized z z (W.covers z)).basis D.E.injective 0 x).mp
    change D.E.A.mulVec x ∈ step (EndHodge.label V.label) (W.H z z) 0
    rw [hF, EndHodge.step_iff (V.polarized z z (V.covers z)).basis, endFiltration_zero]
    exact hp hx
  rw [D.flatIdeal_eq_bot_of_generators (hu.moving D)] at h
  apply bot_unique
  intro T hT
  let t : D.movingLie ℂ := ⟨T,(he _).mpr (hle hT)⟩
  exact congrArg Subtype.val (show t = 0 from h (show t ∈ I from hT))

theorem neutral_ideal (hu : V.UnipotentGenerators z) {J : Submodule ℂ (Mat r)}
    (hle : J ≤ N) (hi : ∀ X ∈ N, ∀ T ∈ J, X*T - T*X ∈ J)
    (hn : ∀ T ∈ J, Commute (grade V.weight V.label (V.H z z)) T) : J = ⊥ :=
  hu.parabolic_ideal (B := B) hle hi (fun T hT =>
    EndHodge.parabolic_of_commute_grade (V.polarized z z (V.covers z)).basis T (hn T hT).symm.eq)

end
end ZilberPink.Coordinates.Variation.UnipotentGenerators

/-! ## Bounding the ideal dimension by the rank of the grading -/

namespace ZilberPink.Coordinates.ModelConjugation
open Module Matrix GradeProjection
open private opposite_inf finrank_le_of_conj off_split from ZilberPink.GradingOrbit
open private Variation.MonodromySplit.rank_two_ad from ZilberPink.RationalCurves.SmallDomains
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
    {J : Submodule ℂ (Mat r)}
local notation "N" => lieSpace (V.rational_algebraicMonodromy z)
local notation "G" => grade V.weight V.label (V.H z z)

private theorem ideal_killing {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L] (I : LieIdeal ℂ L) :
    LieAlgebra.IsKilling ℂ I := by
  refine ⟨bot_unique fun x hx => ?_⟩
  have h : x.val ∈ I.killingCompl := by
    intro y hy
    have he := (LieIdeal.mem_killingCompl ..).mp hx (⟨y,hy⟩ : I) (by simp)
    rw [I.killingForm_eq] at he
    exact he
  have he : x.val ∈ I ⊓ I.killingCompl := ⟨x.property,h⟩
  rw [I.isCompl_killingCompl.inf_eq_bot,LieSubmodule.mem_bot] at he
  exact Subtype.ext he

private theorem bracket_grade_kernel {X : Mat r} (hx : bracket G (bracket G X) = 0) :
    bracket G X = 0 := by
  have hb := (V.polarized z z (V.covers z)).basis
  apply sandwich_inj (isUnit_iff_ne_zero.mpr hb)
  ext i j
  have h := bracket_coord V.weight V.label hb (bracket G X) i j
  rw [hx,map_zero,Matrix.zero_apply] at h
  rw [map_zero,Matrix.zero_apply]
  rcases mul_eq_zero.mp h.symm with ht | ht
  · rw [bracket_coord _ _ hb,ht,zero_mul]
  exact ht

/-- On a rational monodromy ideal, the commutator with the grading
has twice the rank of the action on the flag. -/
theorem monodromy_ideal_grading_rank (hr : RationalSpace J) (hj : J ≤ N)
    (hi : ∀ A ∈ N, ∀ T ∈ J, A*T - T*A ∈ J) :
    (finrank ℂ (J.map (bracket G)) : ℤ) =
      2 * Filtered.rank (parabolicSpace V.label (V.H z z)) J := by
  have h := V.polarized z z (V.covers z)
  have hu := isUnit_iff_ne_zero.mpr h.basis
  obtain ⟨W⟩ := exists_weights V.label
  let p := negative V.weight (V.H z z) W
  let q := positive V.weight (V.H z z) W
  let f := off V.weight V.label (V.H z z)
  have hp : J.map p ≤ J := by
    rintro _ ⟨X,hX,rfl⟩
    unfold p
    rw [negative_apply]
    apply J.sum_mem
    intro k _
    apply J.smul_mem
    change torusOperator V.weight V.label (V.H z z) (W.z k) * X *
      torusOperator V.weight V.label (V.H z z) (W.z k)⁻¹ ∈ J
    rw [←torusOperator_inverse _ _ h.basis (W.valid k)]
    exact (generic_normalizes_ideal (B := B) hr hj hi
      (V.torus_subset_genericGroup z (torusOperator_mem _ _ _ h.basis (W.valid k)))).2 X hX
  have hc (X : Mat r) (hx : X ∈ J) : X.map (starRingEnd ℂ) ∈ J := hr (starRingAut (R := ℂ)) X hx
  have hcc (X : Mat r) : (X.map (starRingEnd ℂ)).map (starRingEnd ℂ) = X := by ext; simp
  have he (X : Mat r) : q X = (p (X.map (starRingEnd ℂ))).map (starRingEnd ℂ) := positive_eq_conj W h X
  have hq : J.map q ≤ J := by
    rintro _ ⟨X,hX,rfl⟩
    rw [he]
    exact hc _ (hp ⟨_,hc _ hX,rfl⟩)
  have hdim : finrank ℂ (J.map p) = finrank ℂ (J.map q) := by
    apply le_antisymm <;> apply finrank_le_of_conj <;>
      rintro _ ⟨X,hX,rfl⟩ <;> refine ⟨_,hc _ hX,?_⟩ <;> rw [he,hcc]
  have hf : J.map f = J.map p ⊔ J.map q := by
    apply le_antisymm
    · rintro _ ⟨X,hX,rfl⟩
      rw [show f X = p X + q X from off_split W h.basis X]
      exact Submodule.add_mem_sup ⟨X,hX,rfl⟩ ⟨X,hX,rfl⟩
    apply sup_le
    · rintro _ ⟨X,hX,rfl⟩
      refine ⟨_,hp ⟨_,hX,rfl⟩,fixed _ _ h.basis ?_⟩
      intro i j hij
      exact (negative_entry _ _ W hu X i j).trans (if_neg (by omega))
    · rintro _ ⟨X,hX,rfl⟩
      refine ⟨_,hq ⟨_,hX,rfl⟩,fixed _ _ h.basis ?_⟩
      intro i j hij
      exact (positive_entry _ _ W hu X i j).trans (if_neg (by omega))
  have hh := Filtered.map_add_kernel (bracket G) J
  have ho := Filtered.map_add_kernel f J
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (J.map p) (J.map q)
  have hn := Filtered.map_add_kernel p J
  rw [show (bracket G).ker = f.ker from ker_bracket_grade _ _ h.basis] at hh
  rw [←hf,show J.map p ⊓ J.map q = ⊥ from opposite_inf W h.basis J,finrank_bot,←hdim] at hs
  rw [show p.ker = _ from negative_ker W h.basis] at hn
  unfold Filtered.rank
  omega

private theorem grade_on_ideal (h : SmallIdeal (B := B) V z J) :
    ∃ D ∈ J, ∀ X ∈ J, bracket D X = bracket G X := by
  obtain ⟨S⟩ := V.exists_monodromySplit_smooth B.smooth z
  have hp : G ∈ lie (V.genericGroup z) := lieSpace_mono
    (V.markedGroup_rational (V.covers z)) (V.rational_genericGroup B.smooth z)
    (pointGroup_le _ _ _ (V.rational_genericGroup B.smooth z) (V.torus_subset_genericGroup z))
    (grade_mem_lie _ _ _ (V.polarized z z (V.covers z)).basis)
  obtain ⟨A,hA,C,hC,he⟩ := S.decompose hp
  obtain ⟨D,hD,hd⟩ := V.ideal_split z h.sub h.bracket hA
  refine ⟨D,hD,fun X hX => ?_⟩
  have hc := (S.commute (h.sub hX) hC).eq
  change D*X-X*D = G*X-X*G
  rw [he,add_mul,mul_add,hc,add_sub_add_right_eq_sub]
  rw [show A = D+(A-D) from (add_sub_cancel D A).symm,add_mul,mul_add,
    (hd X hX).eq,add_sub_add_right_eq_sub]

open private OrbitLoss.ideal_trans from ZilberPink.OrbitLoss.Level

/-- A rational monodromy ideal contributing at most one filtration
direction has dimension at most three if no nonzero complex monodromy
ideal is neutral for the grading. -/
theorem SmallIdeal.finrank_le_three (h : SmallIdeal (B := B) V z J)
    (hn : ∀ {K : Submodule ℂ (Mat r)}, K ≤ N →
      (∀ X ∈ N, ∀ T ∈ K, X*T - T*X ∈ K) → (∀ T ∈ K, Commute G T) → K = ⊥) :
    finrank ℂ J ≤ 3 := by
  have hg := monodromy_ideal_grading_rank h.rational h.sub h.bracket
  by_cases hz : finrank ℂ (J.map (GradeProjection.bracket G)) = 0
  · have he := Submodule.finrank_eq_zero.mp hz
    have hJ := hn h.sub h.bracket fun X hX => sub_eq_zero.mp (he.le ⟨X,hX,rfl⟩)
    rw [hJ,finrank_bot]
    exact Nat.zero_le _
  have ht : finrank ℂ (J.map (GradeProjection.bracket G)) = 2 := by have := h.rank_le;omega
  let L := V.monodromyLie z
  let I : LieIdeal ℂ L :=
    { toSubmodule := J.comap L.toSubmodule.subtype
      lie_mem := fun {a b} hb => h.bracket a.val a.property b.val hb }
  haveI := V.isSemisimple_monodromyLie B.smooth z
  haveI := ideal_killing I
  let f : I →ₗ[ℂ] Mat r := L.toSubmodule.subtype.comp I.toSubmodule.subtype
  have hf : Function.Injective f := Subtype.val_injective.comp Subtype.val_injective
  have hj : f.range = J := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact x.property
    exact fun X hX => ⟨⟨⟨X,h.sub hX⟩,hX⟩,rfl⟩
  obtain ⟨D,hD,hd⟩ := grade_on_ideal h
  let d : I := ⟨⟨D,h.sub hD⟩,hD⟩
  have he (x : I) : f ⁅d,x⁆ = GradeProjection.bracket G (f x) := hd (f x) x.property
  let a := LieAlgebra.ad ℂ I d
  have ha : finrank ℂ a.range = 2 := by
    have hc : f.comp a = (GradeProjection.bracket G).comp f := LinearMap.ext he
    have hh := Filtered.map_add_kernel f a.range
    rw [LinearMap.ker_eq_bot.mpr hf,inf_bot_eq,finrank_bot,add_zero,←LinearMap.range_comp,
      hc,LinearMap.range_comp,hj] at hh
    exact hh.symm.trans ht
  have hs (x : I) (hx : ⁅d,⁅d,x⁆⁆ = 0) : ⁅d,x⁆ = 0 := by
    apply hf
    rw [he,map_zero]
    exact bracket_grade_kernel (by rw [←he,←he,hx,map_zero])
  have hv (K : LieIdeal ℂ I) (hk : ∀ x ∈ K, ⁅d,x⁆ = 0) : K = ⊥ := by
    let R := K.toSubmodule.map f
    have hr : R ≤ J := by rintro _ ⟨x,_,rfl⟩;exact x.property
    have hc : ∀ X ∈ J, ∀ T ∈ R, X*T - T*X ∈ R := by
      rintro X hX _ ⟨y,hy,rfl⟩
      let x : I := ⟨⟨X,h.sub hX⟩,hX⟩
      exact ⟨⁅x,y⁆,K.lie_mem hy,rfl⟩
    have hi := OrbitLoss.ideal_trans L h.sub h.bracket hr hc
    have hR : R = ⊥ := by
      refine hn (hr.trans h.sub) hi ?_
      rintro _ ⟨x,hx,rfl⟩
      apply sub_eq_zero.mp
      change GradeProjection.bracket G (f x) = 0
      rw [←he,hk x hx,map_zero]
    refine bot_unique fun x hx => hf ?_
    exact (show f x = 0 from hR.le ⟨x,hx,rfl⟩).trans (map_zero f).symm
  rw [←hj,LinearMap.finrank_range_of_inj hf]
  exact Variation.MonodromySplit.rank_two_ad d ha hs hv

end
end ZilberPink.Coordinates.ModelConjugation

/-! ## Recovering the rational simple ideals from a spanning family -/

/-! ## Rationality of the simple complex ideals -/

namespace ZilberPink.Coordinates.ModelConjugation
open Module Fuchsian.SpinSquare.Dimension
open private three_le_rank from ZilberPink.FilteredLie.Gluing
open private matrix_conjugate from ZilberPink.SpinDimensionConjugate
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
local notation "N" => lieSpace (V.rational_algebraicMonodromy z)

/-- Each simple ideal occurs in the spanning family. The summands
need not be distinct or independent. -/
theorem ternary_of_spanning {ι : Type*} (D : V.MonodromySplit B.smooth z)
    (J : ι → Submodule ℂ (Mat r)) (he : ⨆ i, J i = N)
    (hr : ∀ i, RationalSpace (J i))
    (hb : ∀ i, ∀ A ∈ N, ∀ T ∈ J i, A*T - T*A ∈ J i)
    (hd : ∀ i, finrank ℂ (J i) ≤ 3) : TernaryIdeals (A := B) D := by
  let L := D.movingLie ℂ
  let f := L.toSubmodule.subtype
  have hl : L.toSubmodule = N := by rw [show L = _ from D.movingLie_complex]; rfl
  let K (i : ι) : LieIdeal ℂ L := {
    toSubmodule := (J i).comap f
    lie_mem := fun {a b} h => hb i a.val (hl ▸ a.property) b.val h }
  letI := D.isSemisimple_movingLie ℂ
  intro I hI
  have covered : ∃ i, I ≤ K i := by
    by_contra! hn
    have hs : N ≤ I.killingCompl.toSubmodule.map f := by
      rw [←he]
      refine iSup_le fun i X hX => ?_
      have hx : X ∈ L.toSubmodule := by rw [hl,←he]; exact le_iSup J i hX
      let x : L := ⟨X,hx⟩
      have hk : x ∈ K i := hX
      have hi := hI.not_le_iff_disjoint.mp (hn i)
      exact ⟨x,I.mem_killingCompl.mpr (fun _ hy => Fuchsian.FrickeIdeal.killing_disjoint hi hy hk),rfl⟩
    have hi : I ≤ I.killingCompl := by
      intro x _
      obtain ⟨v,hv,heq⟩ := hs (show x.val ∈ N from hl ▸ x.property)
      rwa [show v = x from Subtype.ext heq] at hv
    exact hI.ne_bot (I.isCompl_killingCompl.disjoint.eq_bot_of_le hi)
  obtain ⟨i,hi⟩ := covered
  letI := LieAlgebra.IsSemisimple.isSimple_of_isAtom I hI
  letI : Nontrivial I := (LieSubmodule.nontrivial_iff_ne_bot ℂ L L).mpr hI.ne_bot
  have hmin : 3 ≤ finrank ℂ I.toSubmodule := three_le_rank I
  have hmax : finrank ℂ (K i).toSubmodule ≤ 3 := by
    have heq := Submodule.finrank_map_subtype_eq L.toSubmodule (K i).toSubmodule
    exact heq.symm.le.trans ((Submodule.finrank_mono (Submodule.map_comap_le f (J i))).trans (hd i))
  have eq : I = K i := LieSubmodule.toSubmodule_injective
    (Submodule.eq_of_le_of_finrank_le hi (hmax.trans hmin))
  constructor
  · rw [Variation.MonodromySplit.idealCoordinates, Submodule.comap_equiv_eq_map_symm,
      (D.movingLieEquiv ℂ).symm.finrank_map_eq]
    exact le_antisymm ((Submodule.finrank_mono hi).trans hmax) hmin
  rw [eq]
  intro σ v hv
  change D.E.asMatrix ℂ (σ ∘ v) ∈ J i
  rw [matrix_conjugate]
  exact hr i σ _ hv

theorem SmallIdeals.ternary (h : SmallIdeals (B := B) V z) (D : V.MonodromySplit B.smooth z)
    (hd : ∀ J, SmallIdeal (B := B) V z J → finrank ℂ J ≤ 3) : TernaryIdeals (A := B) D := by
  obtain ⟨_,J,hJ,he⟩ := h
  exact ternary_of_spanning D J he (fun i => (hJ i).rational) (fun i => (hJ i).bracket)
    (fun i => hd _ (hJ i))

end
end ZilberPink.Coordinates.ModelConjugation
