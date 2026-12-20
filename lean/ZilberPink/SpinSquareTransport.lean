import ZilberPink.SpinSquareAtlas
import ZilberPink.PartialTransport
import ZilberPink.IntegralSimilitude
import ZilberPink.YPMonodromy

/-!
# Symmetric squares and the determinant twist along every path
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology Matrix.Norms.Frobenius
variable {P : Finset ℂ} {V : Variation (model P) 3}

namespace Roots
variable (L : Roots V) {i j x y : Space P}

def orient (i : Space P) := cx (act (L.J i))

theorem twice (i : Space P) : L.orient i * L.orient i = 1 := (L.sign i).twice

theorem commutes (hi : x ∈ L.patch i) (hj : x ∈ L.patch j) :
    sym (L.atlas.variation.transition hi hj).l * L.orient j =
      L.orient i * twist (V.transition (L.subset _ hi) (L.subset _ hj)).l := by
  rw [L.transition,orient,mul_assoc,(L.sign j).twice,mul_one]
  rfl

private theorem identity_change (r : ℕ) :
    RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ)) = 1 := by
  apply RationalChange.eq_of_left_eq
  simp [RationalChange.ofLattice,LinearMap.toMatrix'_id]

theorem transport (γ : Path ((model P).point x) ((model P).point y)) :
    sym (L.atlas.variation.transportChange γ).l * L.orient x =
      L.orient y * twist (V.transportChange γ).l := by
  let U := L.atlas.variation
  let i := fun t => (model P).value (γ t)
  let K := fun t : unitInterval =>
    sym ((U.transportAlong γ t)⁻¹).l * (L.orient (i t) * twist (V.transportAlong γ t).l)
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    filter_upwards [V.transportAlong_near γ t,U.transportAlong_near γ t] with u hv hu
    obtain ⟨hv,he⟩ := hv
    obtain ⟨hu,hf⟩ := hu
    change V.transition hv _ * V.transportAlong γ u = V.transportAlong γ t at he
    change U.transition hu _ * U.transportAlong γ u = U.transportAlong γ t at hf
    have hh : sym (U.transition hu (U.covers _)).l * L.orient (i u) =
        L.orient (i t) * twist (V.transition hv (V.covers _)).l := L.commutes hu (L.covers _)
    unfold K
    rw [←he,←hf,_root_.mul_inv_rev,RationalChange.mul_l,RationalChange.mul_l,twist_mul,sym_mul,
      ←mul_assoc (L.orient (i t)),←hh]
    simp only [mul_assoc]
    rw [←mul_assoc (sym ((U.transition hu _)⁻¹).l),←sym_mul,←RationalChange.mul_l,inv_mul_cancel,
      RationalChange.one_l,sym_one,one_mul]
  have hh : sym ((U.transportChange γ)⁻¹).l * (L.orient y * twist (V.transportChange γ).l) = L.orient x := by
    simpa only [K,i,Path.source,Path.target,ProjectiveModel.value_point,Variation.transportAlong_zero,
      Variation.transportAlong_one,identity_change,inv_one,RationalChange.one_l,sym_one,twist_one,one_mul,mul_one]
      using hc.apply_eq_of_preconnectedSpace 1 0
  rw [←hh,←mul_assoc,←sym_mul,←RationalChange.mul_l,mul_inv_cancel,RationalChange.one_l,sym_one,one_mul]

theorem loops (x : Space P) (g : FundamentalGroup (model P).Points ((model P).point x)) :
    sym (L.atlas.variation.piMatrices ((model P).point x) g) * L.orient x =
      L.orient x * twist (V.piMatrices ((model P).point x) g) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  rw [←hγ]
  exact L.transport γ

theorem trace_square (x : Space P) (g : FundamentalGroup (model P).Points ((model P).point x)) :
    (V.piMatrices ((model P).point x) (g^2)).trace =
      (sym (L.atlas.variation.piMatrices ((model P).point x) (g^2))).trace := by
  have hd : (V.piMatrices ((model P).point x) g).det^2 = 1 := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    rw [←hγ]
    exact (V.transportChange γ).det_sq_of_integral (V.transportChange_integral γ)
  have he := L.loops x (g^2)
  have hh : (V.piMatrices ((model P).point x) (g^2)).det = 1 := by rw [map_pow,det_pow,hd]
  rw [twist,hh,one_smul] at he
  let A := V.piMatrices ((model P).point x) (g^2)
  let B := sym (L.atlas.variation.piMatrices ((model P).point x) (g^2))
  change B * L.orient x = L.orient x * A at he
  change A.trace = B.trace
  rw [←one_mul A,←L.twice x,mul_assoc,←he,trace_mul_comm,mul_assoc,L.twice,mul_one]

end Roots
end
end ZilberPink.Fuchsian.SpinSquare
