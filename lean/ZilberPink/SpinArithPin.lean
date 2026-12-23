import ZilberPink.SpinArithInner
import ZilberPink.SpinArithFrame
import ZilberPink.PermutedCentroid
import ZilberPink.LieDescentFlat
import ZilberPink.LieDescentLocal
import ZilberPink.MRSpan
import ZilberPink.SpinArithGlobal

/-!
# Traceless normalization forces the canonical correction to vanish on an arithmetic frame
-/

/-!
## Global horizontal endomorphisms act by scalars on simple moving ideals
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

namespace ArithFrame

variable {D} (E : ArithFrame D)

variable {B : ℂ → Mat D.s}

theorem central (h : Horizontal P (E.U none) (E.U none) B) (i : Space P) :
    Centroid D (E.C.bettiEnd B i) := by
  let W := D.moving.variation
  let T := E.C.bettiEnd B
  have hz : Centroid D (T z) := by
    intro v
    have hg : W.algebraicMonodromy z ⊆ (Submodule.span ℂ ((fun g : RationalChange D.s => g.l) '' W.monodromyGroup z) :
        Set (Mat D.s)) := fun _ ht => MatrixWords.affine_mem_span ht.2
    symm
    refine Arithmetic.commutes_on_span _ ?_ (lie_subset_submodule hg (D.adjointMap_mem_monodromyLie v))
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    exact (Variation.transport_end_of_local (E.C.bettiEnd_flat h) γ).symm
  letI := (model P).pathConnected_points
  let γ := PathConnectedSpace.somePath ((model P).point i) ((model P).point z)
  let R := W.transportChange γ
  have hT : T z * R.l = R.l * T i := Variation.transport_end_of_local (E.C.bettiEnd_flat h) γ
  intro u
  have hu : D.E.adjointMap ℂ (R.l.mulVec u) * R.l = R.l * D.E.adjointMap ℂ u := D.flat_bracket γ u
  change T i * _ = _ * T i
  apply ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr R.det_left_ne_zero)).mul_left_cancel
  rw [←mul_assoc,←hT,mul_assoc,←hu,←mul_assoc,(hz _).eq,mul_assoc,hT,←mul_assoc,hu,mul_assoc]

theorem uncenter {G : ℂ → Mat D.s} (h : Horizontal P (E.U none) (E.U none) B)
    (he : B (coord i) = setTrace 0 (G (coord i))) : Centroid D (E.C.bettiEnd G i) := by
  have hj := E.central h i
  let c := (0 - (G (coord i)).trace) / D.s
  have hh : E.C.bettiEnd B i = E.C.bettiEnd G i + c • (1:Mat D.s) := by
    have hu := isUnit_iff_ne_zero.mpr (E.site i).self_of_nhds.2.2.1
    simp only [Realization.bettiEnd,he,setTrace,mul_add,add_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,
      (E.C.C i (coord i)).nonsing_inv_mul hu,c]
  intro u
  have ht := (hj u).eq
  rw [hh,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one] at ht
  exact add_right_cancel ht

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Vanishing in a traceless frame -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

namespace ArithFrame

variable {D} (E : ArithFrame D)

variable {ι : Type} [Fintype ι] (K : Blocks D.moving.variation ι)
    (hK : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j))

include hK in
theorem pinned (δ : ArithmeticDerivation) (hl : ∀ j, ∃ v, (K.part j).Live D.moving.variation i v (coord i)) :
    K.Pinned i (E.raw δ i) (coord i) := by
  have ht (j) : ∀ᶠ t in 𝓝 (coord i), (K.part j).Traceless (E.raw δ i t) := by
    obtain ⟨J,_,hL⟩ := hK j
    exact E.traceless J hL δ i
  have ha := E.site i
  have hb := E.sample δ i
  obtain ⟨A,hA⟩ := K.exists_pinned D.moving.weighted.weight hl ((ha.mono fun _ h => h.1).and hb)
    (fun j => (ht j).mono fun _ h => h.sub (ht j).self_of_nhds)
  have h₀ : ∀ᶠ t in 𝓝 (coord i), SolvesAt (E.U none) (arithVel δ (E.U none)) (fun _ => 0) t := by
    filter_upwards [ha] with t h
    simpa only [SolvesAt,E.vel δ none h.1.1,mul_zero,zero_mul,sub_zero,zero_add] using hasDerivAt_const t (0:Mat D.s)
  obtain ⟨G,hg,hG⟩ := shift_solution A hb.self_of_nhds.det (ha.mono fun _ h => h.2.2.2) h₀
  have hC : K.Canonical E.C δ G (coord i) := ⟨i,ha.mono fun _ h => h.2,hA.congr hg.symm⟩
  obtain ⟨B,hB,h⟩ := E.global K hK δ
  have hc := E.uncenter hB (h _ (coord_notMem i) G hC hG)
  have he : E.C.bettiEnd G i = A := by
    have hh := hg.eq_of_nhds
    simp only [discrepancy,mul_sub,zero_mul,sub_zero,←mul_assoc] at hh
    exact sub_right_inj.mp hh
  rw [he] at hc
  have hz : A = 0 := by
    apply K.eq_zero
    · intro j
      have hm := (ht j).self_of_nhds.sub (hA j).1.self_of_nhds
      simpa only [raw,sub_sub_cancel] using hm
    intro j
    obtain ⟨J,hJ,hL⟩ := hK j
    obtain ⟨c,hs⟩ := hc.scalar_on_atom hJ
    let Q := (K.part j).proj
    refine ⟨c,ext_iff_mulVec.mpr fun v => ?_⟩
    have hv : Q.sectionMap.mulVec v ∈ D.idealCoordinates J := hL.image ▸ ⟨v,rfl⟩
    change (Q.q * A * Q.sectionMap).mulVec v = _
    rw [←mulVec_mulVec,←mulVec_mulVec,hs _ hv,mulVec_smul,mulVec_mulVec,Q.right_inv,one_mulVec,smul_mulVec,one_mulVec]
  simpa only [hz,sub_zero,raw] using hA

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
