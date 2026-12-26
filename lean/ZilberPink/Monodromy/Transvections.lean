import ZilberPink.FilteredLie.Gluing
import ZilberPink.MLLieAdjoint
import ZilberPink.PermutedCentroidLinear
import ZilberPink.RationalCurves.Ideals
import ZilberPink.TransvectionCurve
import ZilberPink.TransvectionIndependent

/-!
# Transvections and rational simple ideals

A rank-one square-zero increment supplies a rational line in the moving
Lie algebra. Every simple ideal on which it acts is rational.
-/

namespace ZilberPink.Coordinates
open Matrix Set Module Fuchsian.SpinSquare.Permuted
open scoped ComplexOrder
noncomputable section
variable {r : ℕ}

def RankOneReturn (e : RationalChange r) : Prop := (e.l - 1)^2 = 0 ∧ (e.l - 1).rank = 1

namespace Transvection

private theorem rank_one_sandwich {N : Mat r} (hn : N.rank = 1) (X : Mat r) :
    ∃ c : ℂ, N * X * N = c • N := by
  let L := N.mulVecLin.range
  have hL : finrank ℂ L = 1 := hn
  obtain ⟨v, hv⟩ : ∃ v : L, v ≠ 0 := by
    letI : Nontrivial L := nontrivial_of_finrank_pos (by rw [hL]; decide)
    exact exists_ne 0
  have he (w : Vec r) : ∃ c : ℂ, c • v.val = N.mulVec w := by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hL hv (⟨_,⟨w, rfl⟩⟩ : L)
    exact ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨c, hc⟩ := he (X.mulVec v.val)
  refine ⟨c, Matrix.ext_iff_mulVec.mpr fun w => ?_⟩
  obtain ⟨a, ha⟩ := he w
  rw [←mulVec_mulVec,←mulVec_mulVec, smul_mulVec,←ha, mulVec_smul, mulVec_smul,←hc, smul_comm]

variable {A : ModelObj} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)

private theorem fixed_coordinates (u : Vec D.s) (h : RatMat (D.E.asMatrix ℂ u)) (σ : ℂ ≃+* ℂ) :
    σ ∘ u = u := by
  apply (D.E.left_asMatrix ℂ).injective
  have he := funext (σ.toRingHom.map_mulVec D.E.A u)
  change σ ∘ (D.E.A.mulVec u) = (D.E.A.map σ).mulVec (σ ∘ u) at he
  rw [D.E.rational_A] at he
  exact (congrArg EndHodge.unpack he.symm).trans (h σ)

/-- The image of the squared adjoint is exactly the line of the logarithm. -/
theorem square_range (u : Vec D.s) (hs : (D.E.asMatrix ℂ u)^2 = 0)
    (hr : (D.E.asMatrix ℂ u).rank = 1) :
    ((D.E.adjointMap ℂ u)^2).mulVecLin.range = Submodule.span ℂ {u} := by
  let N := D.E.asMatrix ℂ u
  let M := (D.E.adjointMap ℂ u)^2
  have hn : N ≠ 0 := by
    intro e
    change N.rank = 1 at hr
    simp [e] at hr
  have hd (v : Vec D.s) : D.E.asMatrix ℂ (M.mulVec v) = (-2 : ℂ) • (N * D.E.asMatrix ℂ v * N) := by
    change D.E.asMatrix ℂ (((D.E.adjointMap ℂ u)^2).mulVec v) = _
    rw [pow_two,←mulVec_mulVec, D.E.adjoint_mulVec, D.E.adjoint_mulVec, D.moving_br_matrix, D.moving_br_matrix]
    change N * (N * _ - _ * N) - (N * _ - _ * N) * N = _
    have h : N * N = 0 := by rwa [←pow_two]
    rw [mul_sub, sub_mul,←mul_assoc N N, h, zero_mul, mul_assoc _ N N, h, mul_zero, neg_smul, two_smul,←mul_assoc]
    abel
  have he (v : Vec D.s) : ∃ c : ℂ, c • u = M.mulVec v := by
    obtain ⟨c, hc⟩ := rank_one_sandwich hr (D.E.asMatrix ℂ v)
    refine ⟨-2*c,(D.E.left_asMatrix ℂ).injective ?_⟩
    rw [map_smul, hd, hc, smul_smul]
  have hN : N ∈ V.monodromyLie z := D.movingLie_complex ▸ (show N ∈ D.movingLie ℂ from ⟨u, rfl⟩)
  obtain ⟨Y, hY, hy⟩ := V.exists_lie_monodromy_adjoint (V.normalMonodromy_smooth A.smooth z) hN
  obtain ⟨v, hv⟩ : Y ∈ D.movingLie ℂ := D.movingLie_complex.symm ▸ (show Y ∈ V.monodromyLie z from hY)
  have hY' := sandwich_ne_zero (weil_posDef (V.polarized z z (V.covers z))) hy hn
  obtain ⟨c, hc⟩ := he v
  have hh : c ≠ 0 := by
    intro h
    have ht := hd v
    rw [←hc, h, zero_smul, map_zero, hv] at ht
    exact smul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hY' ht.symm
  refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr ?_))
  · rintro _ ⟨w, rfl⟩
    exact Submodule.mem_span_singleton.mpr (he w)
  exact ⟨c⁻¹ • v, by change M.mulVec _ = _; rw [mulVec_smul,←hc, inv_smul_smul₀ hh]⟩

theorem coordinates {e : RationalChange r} (he : e ∈ V.monodromyGroup z) (ht : RankOneReturn e) :
    ∃ u : Vec D.s, u ≠ 0 ∧ D.E.asMatrix ℂ u = e.l - 1 ∧ (∀ σ : ℂ ≃+* ℂ, σ ∘ u = u) ∧
      ((D.E.adjointMap ℂ u)^2).mulVecLin.range = Submodule.span ℂ {u} := by
  have h : 1 + (e.l - 1) ∈ V.algebraicMonodromy z := by
    rw [add_sub_cancel]
    exact mem_matrixClosure _ he
  have hn : e.l - 1 ∈ V.monodromyLie z := (V.rational_algebraicMonodromy z).squareZero_mem_lie h ht.1
  rw [←D.movingLie_complex] at hn
  obtain ⟨u, hu⟩ := hn
  refine ⟨u, ?_, hu, fixed_coordinates D u ?_, square_range D u (hu ▸ ht.1) (hu ▸ ht.2)⟩
  · rintro rfl
    have hr := ht.2
    simp [←hu] at hr
  rw [hu]
  intro σ
  ext i j
  obtain ⟨q, hq⟩ := e.l_rat i j
  simp only [Matrix.map_apply, Matrix.sub_apply,←hq, map_sub, map_ratCast]
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

variable {P : Finset ℂ} {W : Variation (AffineLine.model P) r} {x : AffineLine.Space P}
    (E : W.MonodromySplit (AffineLine.smooth P) x)

/-- A real quadratic multiplier cannot preserve a nonzero rational line. -/
theorem no_multiplier {u : Vec E.s} (hu : u ≠ 0) (hf : ∀ σ : ℂ ≃+* ℂ, σ ∘ u = u)
    (hr : ((E.E.adjointMap ℂ u)^2).mulVecLin.range = Submodule.span ℂ {u}) :
    ¬ Nonempty (Multiplier E) := by
  rintro ⟨M⟩
  have ha : u ∈ ((E.E.adjointMap ℂ u)^2).mulVecLin.range := by
    rw [hr]; exact Submodule.subset_span (mem_singleton _)
  obtain ⟨v, hv⟩ := ha
  change ((E.E.adjointMap ℂ u)^2).mulVec v = u at hv
  have hb : M.B.mulVec u ∈ Submodule.span ℂ {u} := by
    rw [←hr]
    refine ⟨M.B.mulVec v, ?_⟩
    change ((E.E.adjointMap ℂ u)^2).mulVec (M.B.mulVec v) = _
    rw [mulVec_mulVec,←((M.centroid u).pow_right 2).eq,←mulVec_mulVec, hv]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb
  have he (σ : ℂ ≃+* ℂ) : σ c = c := by
    have := M.rat.act hc.symm σ
    rw [hf σ] at this
    exact smul_left_injective ℂ hu (this.symm.trans hc.symm)
  obtain ⟨q, rfl⟩ := rational_of_fixed he
  exact M.no_eigen hu q hc.symm

theorem no_multiplier_of_return {e : RationalChange r} (he : e ∈ W.monodromyGroup x) (ht : RankOneReturn e) :
    ¬ Nonempty (Multiplier E) := by
  obtain ⟨u, hu, _, hf, hr⟩ := coordinates (A := ClosedFamily.plane P) E he ht
  exact no_multiplier E hu hf hr

end Transvection
end
end ZilberPink.Coordinates

/-!
## Transvections force rationality of the simple monodromy ideals on which they act
-/

namespace ZilberPink.Coordinates
open Matrix Set Module Fuchsian.SpinSquare Fuchsian.SpinSquare.Dimension
open private three_le_rank from ZilberPink.FilteredLie.Gluing
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)

def Variation.TransvectionGenerators (V : Variation A.M r) (z : A.X) : Prop :=
  ∃ G : Set (RationalChange r), Subgroup.closure G = V.monodromyGroup z ∧ ∀ g ∈ G, RankOneReturn g

theorem Variation.TransvectionGenerators.unipotent (h : V.TransvectionGenerators (A := A) z) :
    V.UnipotentGenerators z := by
  obtain ⟨G, hG, hg⟩ := h
  exact ⟨G, hG, fun g e => ⟨2,(hg g e).1⟩⟩

namespace Transvection
variable (J : LieIdeal ℂ (D.movingLie ℂ))

theorem simple_dim_three (hJ : IsAtom J) (hb : finrank ℂ (D.idealCoordinates J) ≤ 7) :
    finrank ℂ (D.idealCoordinates J) = 3 := by
  letI := D.isSemisimple_movingLie ℂ
  letI := LieAlgebra.IsSemisimple.isSimple_of_isAtom J hJ
  letI : Nontrivial J := (LieSubmodule.nontrivial_iff_ne_bot ℂ _ _).mpr hJ.ne_bot
  have he : finrank ℂ (D.idealCoordinates J) = finrank ℂ J := by
    rw [Variation.MonodromySplit.idealCoordinates, Submodule.comap_equiv_eq_map_symm]
    exact (D.movingLieEquiv ℂ).symm.finrank_map_eq _
  rw [he] at hb ⊢
  exact le_antisymm (Fuchsian.FrickeIdeal.simple_dimension J hb) (three_le_rank J)

private theorem defined_of_fixed (hJ : IsAtom J) {u : Vec D.s} (hu : u ≠ 0)
    (hf : ∀ σ : ℂ ≃+* ℂ, σ ∘ u = u) (hm : u ∈ D.idealCoordinates J) : Permuted.Defined (D.idealCoordinates J) := by
  intro σ v hv
  apply (D.mem_pullIdeal J σ v).mp
  suffices h : J ≤ D.pullIdeal J σ from h hv
  by_contra e
  have ha : D.movingLieEquiv ℂ u ∈ J ⊓ D.pullIdeal J σ :=
    ⟨hm,(D.mem_pullIdeal J σ u).mpr (by rwa [hf])⟩
  rw [(hJ.not_le_iff_disjoint.mp e).eq_bot, LieSubmodule.mem_bot] at ha
  exact hu ((D.movingLieEquiv ℂ).injective (ha.trans (map_zero _).symm))

/-- Since the squared adjoint preserves both ideals, its image line lies in one of them. -/
theorem side {u : Vec D.s}
    (hr : ((D.E.adjointMap ℂ u)^2).mulVecLin.range = Submodule.span ℂ {u}) :
    u ∈ D.idealCoordinates J ∨ u ∈ D.idealCoordinates J.killingCompl := by
  let M := (D.E.adjointMap ℂ u)^2
  have hi (K : LieIdeal ℂ (D.movingLie ℂ)) (a) (ha : a ∈ D.idealCoordinates K) :
      M.mulVec a ∈ D.idealCoordinates K := by
    change D.movingLieEquiv ℂ (((D.E.adjointMap ℂ u)^2).mulVec a) ∈ K
    rw [pow_two,←mulVec_mulVec, D.E.adjoint_mulVec, D.E.adjoint_mulVec, D.movingLieEquiv_br, D.movingLieEquiv_br]
    exact K.lie_mem (K.lie_mem ha)
  have hu : u ∈ M.mulVecLin.range := hr.symm ▸ Submodule.subset_span (mem_singleton _)
  obtain ⟨v, hv⟩ := hu
  have he : v ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
    rw [ideal_sup_complement (A := A) D J]; trivial
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp he
  change M.mulVec (a+b) = u at hv
  by_cases h : M.mulVec a = 0
  · rw [mulVec_add, h, zero_add] at hv
    exact .inr (hv ▸ hi _ _ hb)
  have hm : M.mulVec a ∈ Submodule.span ℂ {u} := by rw [←hr]; exact ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
  have hn : c ≠ 0 := by rintro rfl; exact h (hc.symm.trans (zero_smul _ _))
  exact .inl ((Submodule.smul_mem_iff _ hn).mp (hc.symm ▸ hi J a ha))

theorem defined_or_commutes (hJ : IsAtom J) {e : RationalChange r}
    (he : e ∈ V.monodromyGroup z) (ht : RankOneReturn e) :
    Permuted.Defined (D.idealCoordinates J) ∨ ∀ v ∈ D.idealCoordinates J, Commute e.l (D.E.asMatrix ℂ v) := by
  obtain ⟨u, hu, he', hf, hr⟩ := coordinates D he ht
  rcases side D J hr with h|h
  · exact .inl (defined_of_fixed D J hJ hu hf h)
  right
  intro v hv
  have hb : D.movingLieEquiv ℂ (D.E.br ℂ u v) ∈ J ⊓ J.killingCompl := by
    rw [D.movingLieEquiv_br]
    exact ⟨J.lie_mem hv, lie_mem_left ℂ _ _ _ _ h⟩
  letI := D.isKilling_movingLie ℂ
  rw [J.isCompl_killingCompl.inf_eq_bot, LieSubmodule.mem_bot] at hb
  have hc := congrArg Subtype.val hb
  change D.E.asMatrix ℂ (D.E.br ℂ u v) = 0 at hc
  rw [D.moving_br_matrix, he', sub_eq_zero, sub_mul, mul_sub, one_mul, mul_one] at hc
  exact sub_left_inj.mp hc

private theorem commute_closure {G : Set (RationalChange r)} (X : Mat r)
    (h : ∀ g ∈ G, Commute g.l X) {g : RationalChange r} (hg : g ∈ Subgroup.closure G) : Commute g.l X := by
  refine Subgroup.closure_induction (p := fun e _ => Commute e.l X) h (Commute.one_left _) ?_ ?_ hg
  · exact fun _ _ _ _ ha hb => ha.mul_left hb
  intro e _ he
  change e.v * X = X * e.v
  calc
    _ = e.v * (X * e.l) * e.v := by rw [mul_assoc, mul_assoc, e.lv, mul_one]
    _ = _ := by rw [←he.eq,←mul_assoc, e.vl, one_mul]

/-- Each simple ideal is defined over the rationals, in any Lie dimension. -/
theorem defined_of_generators (hJ : IsAtom J) (hg : V.TransvectionGenerators (A := A) z) :
    Permuted.Defined (D.idealCoordinates J) := by
  by_contra hn
  obtain ⟨G, hG, h⟩ := hg
  apply hJ.ne_bot
  refine bot_unique fun w hw => ?_
  obtain ⟨v, rfl⟩ := (D.movingLieEquiv ℂ).surjective w
  have he (g) (hg : g ∈ G) : Commute g.l (D.E.asMatrix ℂ v) :=
    (defined_or_commutes D J hJ (hG ▸ Subgroup.subset_closure hg) (h g hg)).resolve_left hn v hw
  let U := Submodule.span ℂ (RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r)))
  have ht : V.algebraicMonodromy z ⊆ (U : Set (Mat r)) := fun _ h => MatrixWords.affine_mem_span h.2
  have hv : v = 0 := by
    apply D.adjointMap_injective ℂ
    rw [map_zero]
    refine Matrix.ext_iff_mulVec.mpr fun u => ?_
    rw [D.E.adjoint_mulVec, zero_mulVec]
    apply (D.E.left_asMatrix ℂ).injective
    rw [D.moving_br_matrix, map_zero, sub_eq_zero]
    symm
    have hu : D.E.asMatrix ℂ u ∈ V.monodromyLie z := by rw [←D.movingLie_complex]; exact ⟨u, rfl⟩
    refine Arithmetic.commutes_on_span _ ?_ (lie_subset_submodule ht hu)
    rintro _ ⟨g, hg, rfl⟩
    exact commute_closure _ he (hG.symm ▸ hg)
  simp [hv]

theorem ternary_of_generators (hg : V.TransvectionGenerators (A := A) z)
    (hd : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J → finrank ℂ (D.idealCoordinates J) ≤ 7) :
    TernaryIdeals (A := A) D :=
  fun K hK => ⟨simple_dim_three D K hK (hd K hK), defined_of_generators D K hK hg⟩

/-- In Lie dimension at most seven a single rational extremal element suffices. -/
theorem ternary_of_extremal (hd : V.monodromyDimension z ≤ 7) {u : Vec D.s} (hu : u ≠ 0)
    (hf : ∀ σ : ℂ ≃+* ℂ, σ ∘ u = u)
    (hr : ((D.E.adjointMap ℂ u)^2).mulVecLin.range = Submodule.span ℂ {u}) : TernaryIdeals (A := A) D := by
  letI := D.isSemisimple_movingLie ℂ
  have hs : D.s ≤ 6 := by rw [D.rank_eq]; have := V.monodromy_dimensions A.smooth z; omega
  have hh (J : LieIdeal ℂ (D.movingLie ℂ)) (hJ : IsAtom J) : finrank ℂ (D.idealCoordinates J) = 3 := by
    apply simple_dim_three D J hJ
    have := (D.idealCoordinates J).finrank_le
    rw [finrank_pi, Fintype.card_fin] at this
    omega
  have eq (J K : LieIdeal ℂ (D.movingLie ℂ)) (hJ : IsAtom J) (hK : IsAtom K) (hj : Disjoint J K) :
      D.idealCoordinates J = D.idealCoordinates K.killingCompl := by
    refine Submodule.eq_of_le_of_finrank_le (fun u hu => K.mem_killingCompl.mpr
      (fun v hv => Fuchsian.FrickeIdeal.killing_disjoint hj.symm hv hu)) ?_
    have hc := coordinates_compl (A := A) D K
    have := Submodule.finrank_sup_add_finrank_inf_eq (D.idealCoordinates K) (D.idealCoordinates K.killingCompl)
    rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, finrank_pi, Fintype.card_fin, hh K hK] at this
    rw [hh J hJ]
    omega
  intro K hK
  refine ⟨hh K hK, ?_⟩
  rcases side D K hr with hm|hm
  · exact defined_of_fixed D K hK hu hf hm
  rcases eq_bot_or_exists_atom_le K.killingCompl with hz|⟨I, hI, hi⟩
  · change D.movingLieEquiv ℂ u ∈ K.killingCompl at hm
    rw [hz, LieSubmodule.mem_bot] at hm
    exact (hu ((D.movingLieEquiv ℂ).injective (hm.trans (map_zero _).symm))).elim
  have hki := K.isCompl_killingCompl.disjoint.mono_right hi
  rw [←eq I K hI hK hki.symm] at hm
  rw [eq K I hK hI hki]
  exact compl_defined (A := A) D I (defined_of_fixed D I hI hu hf hm)

theorem ternary_of_return (hd : V.monodromyDimension z ≤ 7)
    {e : RationalChange r} (he : e ∈ V.monodromyGroup z) (ht : RankOneReturn e) : TernaryIdeals (A := A) D := by
  obtain ⟨u, hu, _, hf, hr⟩ := coordinates D he ht
  exact ternary_of_extremal D hd hu hf hr

end Transvection
end
end ZilberPink.Coordinates
