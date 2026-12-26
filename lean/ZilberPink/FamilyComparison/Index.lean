import ZilberPink.ACNIndex
import ZilberPink.LowFamilyLift

/-!
# Bounding the index of the moving monodromy extension

There are two restrictions of the tube group. The first fixes the moving character.
The second puts the image in the geometric closure.
-/

/-!
## The index of restriction to the geometric closure

A principal element of level three whose positive power belongs
to a rational algebraic matrix group already belongs to the group.
Apply this in the invariant integral marking of the extension
-/

namespace ZilberPink.Coordinates
open Function Set Arithmetic PrincipalLevel Tensor
noncomputable section
variable {r : ℕ} {Γ : Type} [Group Γ]

private theorem principal_of_power {G : Set (Mat r)} (hG : RationalGroup G)
    {e : RationalChange r} (he : e.Principal 3) {n : ℕ} (hn : 0 < n)
    (hi : (e^n).integral) (hg : (e^n).l ∈ G) : e.l ∈ G := by
  obtain ⟨D⟩ := exists_lineDetector hG
  have hv : (rho D.m D.k e.l).mulVec D.v = D.v := by
    rcases D.sign hi hg with h|h
    · exact he.fixed_tensor (Or.inl rfl) hn h
    refine he.fixed_tensor (Or.inl rfl) (Nat.add_pos_left hn n) ?_
    rw [pow_add, RationalChange.mul_l, rho_mul,← Matrix.mulVec_mulVec, h, Matrix.mulVec_neg, h, neg_neg]
  exact (D.detects _).mpr ⟨e.det_left_ne_zero, 1, one_ne_zero, hv.trans (one_smul _ _).symm⟩

private def asChange (ρ : Γ →* Square ℚ r) : Γ →* RationalChange r :=
  let T := (algebraMap ℚ ℂ).mapMatrix.toMonoidHom.comp ρ
  { toFun g := ⟨T g, T g⁻¹, by rw [←map_mul, mul_inv_cancel, map_one], by rw [←map_mul, inv_mul_cancel, map_one],
      fun i j => ⟨ρ g i j, rfl⟩, fun i j => ⟨ρ g⁻¹ i j, rfl⟩⟩
    map_one' := RationalChange.eq_of_left_eq (map_one T)
    map_mul' g h := RationalChange.eq_of_left_eq (map_mul T g h) }

theorem IntegralRepresentation.index_closureSubgroup {N : Subgroup Γ} (σ : N →* Square ℚ r)
    {ρ : Γ →* Square ℚ r} (U : IntegralRepresentation ρ) (hf : (closureSubgroup σ ρ).FiniteIndex) :
    (closureSubgroup σ ρ).index ≤ 3^(r*r) := by
  let J := closureSubgroup σ ρ
  let C := asChange ρ
  let G := matrixClosure (J.map C)
  let t := (MulAut.conj U.e).toMonoidHom.comp C
  have he g : cast ℂ (U.σ g) = (t g).l := U.compares g
  have hi g : (t g).integral := by
    refine ⟨fun i j => ⟨U.σ g i j, congrFun (congrFun (he g) i) j⟩, fun i j => ⟨U.σ g⁻¹ i j, ?_⟩⟩
    have ht := he g⁻¹
    rw [map_inv t] at ht
    exact congrFun (congrFun ht i) j
  have ho g : U.e.reverse.act (t g).l = (C g).l := U.e.reverse_act _
  let K := integralKernel U.σ 3
  have step g (hg : g ∈ K) : InClosure ℚ (range σ) (ρ g) := by
    have hp : (t g).Principal 3 := ⟨_, he g,(mem_integralKernel _ _ _).mp hg⟩
    let n := J.index.factorial
    have hpow : g^n ∈ J := J.pow_mem_of_index_ne_zero_of_dvd hf.index_ne_zero _
      (fun a ha h => Nat.dvd_factorial ha h)
    have hmem : (C g).l ∈ G := by
      rw [← ho]
      apply principal_of_power (U.e.reverse.rational_preimage (rational_matrixClosure _)) hp
        (Nat.factorial_pos _) (by rw [←map_pow]; exact hi _)
      change U.e.reverse.act ((t g)^n).l ∈ G
      rw [← map_pow, ho]
      exact mem_matrixClosure _ ⟨_, hpow, rfl⟩
    apply inClosure_iff_entries.mpr
    intro p h
    let f := algebraMap ℚ ℂ
    have ev a : MvPolynomial.eval (entries (C a).l) (p.map f) = f (MvPolynomial.eval (entries (ρ a)) p) := by
      change MvPolynomial.eval (f ∘ entries (ρ a)) _ = _
      rw [MvPolynomial.eval_map,← MvPolynomial.eval₂_comp]
    apply f.injective
    rw [map_zero,←ev]
    apply inClosure_iff_entries.mp (MatrixWords.mem_affine_iff_inClosure.mp hmem.2)
    rintro _ ⟨_,⟨a, ha, rfl⟩, rfl⟩
    rw [ev, inClosure_iff_entries.mp ha.1 p h, map_zero]
  have hk : K ≤ J := fun g hg => ⟨step g hg, step g⁻¹ (K.inv_mem hg)⟩
  obtain ⟨hn, hb⟩ := index_integralKernel U.σ 3
  exact (Nat.le_of_dvd hn (Subgroup.index_dvd_of_le hk)).trans hb

end
end ZilberPink.Coordinates

/-!
## Degree of an integral moving extension on the total space
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function Arithmetic Coordinates AffineLine
open private traceAction from ZilberPink.AOStabilizer
noncomputable section
variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) (x : B)
variable (V : Variation (model (D.X x).P) r)

private theorem index_vertical :
    (traceStabilizer (matrixTrace (D.rationalVertical x V))).index =
      (traceOrbit (D.action x) (D.hodgeTrace x V)).ncard := by
  let T := D.splitExact x
  let Γ := FundamentalGroup D.Tube (D.mark x)
  let N := D.verticalGroup x
  let χ := matrixTrace (D.rationalVertical x V)
  letI := traceAction N ℚ
  let f (t : (D.X x).G → ℤ) (a : N) : ℚ := t (T.kernelEquiv.symm a)
  have hi : Injective f := by
    intro u v e
    funext b
    obtain ⟨a, rfl⟩ := T.kernelEquiv.symm.surjective b
    exact Int.cast_injective (congrFun e a)
  have hh (g : Γ) : f (D.hodgeTrace x V ∘ T.conjugation g⁻¹) = g • χ := by
    funext b
    change (D.hodgeTrace x V (T.conjugation g⁻¹ (T.kernelEquiv.symm b)) : ℚ) =
      matrixTrace (D.rationalFiber x V) (T.kernelEquiv.symm (conj N g⁻¹ b))
    rw [D.hodgeTrace_rational]
    exact congrArg (fun a => (D.hodgeTrace x V (T.kernelEquiv.symm (conj N g⁻¹ a)) : ℚ))
      (T.kernelEquiv.apply_symm_apply b)
  have he : f '' traceOrbit T.conjugation (D.hodgeTrace x V) = MulAction.orbit Γ χ := by
    ext u
    constructor
    · rintro ⟨_,⟨g, rfl⟩, rfl⟩
      exact ⟨g⁻¹, by simpa only [inv_inv] using (hh g⁻¹).symm⟩
    rintro ⟨g, rfl⟩
    exact ⟨_, mem_range_self g⁻¹, hh g⟩
  change (MulAction.stabilizer Γ χ).index = _
  rw [MulAction.index_stabilizer,← he, ncard_image_of_injective _ hi,
    ← D.reached_total x (show TraceOver _ r (D.hodgeTrace x V) from
      ⟨D.integralFiber x V, fun a => (D.hodgeTrace_fiber x V a).symm⟩), D.reached_action]

/-- The first index is the size of the moving trace orbit. The second
accounts for restricting the extension to the geometric matrix closure. -/
theorem exists_bounded_verticalLift (E : V.MonodromySplit (smooth _) (ClosedFamily.mark (D.X x).w))
    (h : D.FiniteHodgeOrbit x E.moving.variation) :
    ∃ L : D.VerticalLift x V E, L.H.index ≤ 3^(E.s*E.s) *
      (traceOrbit (D.action x) (D.hodgeTrace x E.moving.variation)).ncard := by
  let W := E.moving.variation
  let z := ClosedFamily.mark (D.X x).w
  let σ := D.rationalVertical x W
  let H := traceStabilizer (matrixTrace σ)
  have hf : H.FiniteIndex := finiteIndex_traceStabilizer ((D.finite_iff_vertical x W).mp h)
  have hn := le_traceStabilizer σ
  obtain ⟨R, hR⟩ := W.exists_integral_monodromy_matrices z
  have he := (D.vertical_range x W).trans (W.integerPi_cast_range z ℚ R hR)
  obtain ⟨A, _, P, hp, hs, hi⟩ := E.rational_extension R hR (insideRep σ H)
    ((insideRep_range σ H hn).trans he) (insideRep_invariant σ H le_rfl)
  obtain ⟨U⟩ := exists_integralRepresentation A.matrixAction P hp hs
    (fun g a ha => by rw [A.matrixAction_mulVec]; exact hi g a ha)
  let J := A.geometricSubgroup
  have hj := A.le_geometricSubgroup hn
  obtain ⟨T, hT, _⟩ := E.rational_extension R hR (insideRep σ J)
    ((insideRep_range σ J hj).trans he) (insideRep_invariant σ J A.geometricSubgroup_le)
  let L : D.VerticalLift x V E :=
    ⟨J, hj, A.finiteIndex_geometricSubgroup R hR he.symm.subset hn hf, A.restrictGeometric,
      fun C => (hT C).trans (hT _).symm, A.restrictGeometric_inClosure hn,
      ⟨U.e, U.σ.comp (Subgroup.inclusion A.geometricSubgroup_le), fun g => U.compares _⟩⟩
  refine ⟨L, ?_⟩
  change (A.geometricOvergroup.map H.subtype).index ≤ _
  rw [Subgroup.index_map_subtype,← D.index_vertical x W]
  exact Nat.mul_le_mul_right H.index (U.index_closureSubgroup (insideRep σ H)
    (A.finiteIndex_geometricOvergroup R hR ((insideRep_range σ H hn).trans he).symm.subset))

end
end ZilberPink.Energy.Characters.Family
