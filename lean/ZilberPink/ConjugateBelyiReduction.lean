import ZilberPink.ConjugateBelyiDescent
import ZilberPink.ConjugateMovingOriginal

/-!
# Testing arithmetic connections on the thrice-punctured sphere
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates Set Function AffineLine Tannakian Arithmetic
noncomputable section

variable {P Q : Finset ℂ} {r s : ℕ} (hp : ∀ t ∈ P, IsAlgebraic ℚ t)

include hp in
theorem ArithmeticConnection.of_intertwiner {U : Variation (model P) r} {W : Variation (model P) s}
    (h : ArithmeticConnection U) {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val)
    (A : Matrix (Fin r) (Fin s) ℂ) (hi : Injective A.mulVec)
    (he : ∀ g, A * W.piMatrices ((model P).point x) g = U.piMatrices ((model P).point x) g * A) :
    ArithmeticConnection W := by
  obtain ⟨L,hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B := LinearMap.toMatrix' L
  have hb : B * A = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec,Matrix.one_mulVec,show B = LinearMap.toMatrix' L from rfl,LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hL v
  let ρ := U.piMatrices ((model P).point x)
  let τ := W.piMatrices ((model P).point x)
  have ht (g) : τ g = B * ρ g * A := by rw [Matrix.mul_assoc,← he,← Matrix.mul_assoc,hb,Matrix.one_mul]
  have hu : matrixTrace τ ∈ coefficients ρ := by
    apply trace_mem (coefficients ρ).toSubmodule
    intro i j
    simp only [ht]
    exact sandwich_mem _ _ (fun i j => entry_mem ρ (true,i,j)) B A i j
  apply of_joint_power hp (fun _ : Unit => U) W (fun _ => h) hx (m:=1) (by decide)
  rw [show powerTrace 1 τ = matrixTrace τ from funext fun g => by rw [powerTrace,pow_one];rfl]
  exact coefficients_le_joint _ () hu

include hp in
theorem ArithmeticConnection.of_push (hq : ∀ t ∈ Q, IsAlgebraic ℚ t) (B : PolynomialCover P Q)
    {n : ℕ} (D : DirectImage.Charts B.regular n) (W : Variation (model P) r)
    (h : ArithmeticConnection (D.push W)) : ArithmeticConnection W := by
  obtain ⟨u⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨w,hw,hx⟩ := Specialization.algebraic_near (coord u) ((PathCover.isOpen_punctured P).mem_nhds (coord_notMem u))
  let x := of w hw
  refine of_intertwiner hp (h.cover_pull hp hq B) (x:=x) hx (DirectImage.insertAt (D.mark x))
    (DirectImage.insertAt_injective _) fun g => ?_
  rw [(D.push W).piMatrices_pullback B.regular]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  exact D.transport W γ

def ThreePointConnections : Prop :=
  ∀ W : WeightedVariation (model {0,1}) 0, ArithmeticConnection W.V

include hp in
theorem ThreePointConnections.arithmetic (h : ThreePointConnections) (V : Variation (model P) r) :
    ArithmeticConnection V := by
  obtain ⟨z⟩ := (inferInstance : Nonempty (Space P))
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) z
  apply (ArithmeticConnection.iff_moving D hp).mpr
  obtain ⟨Q,hQ,ha,⟨C⟩⟩ := exists_belyi_cover P hp
  apply (ArithmeticConnection.iff_restrict ha hp hQ).mpr
  let W := D.moving.variation.pullback (inclusion_regular hQ)
  obtain ⟨y⟩ := (inferInstance : Nonempty (Space {0,1}))
  obtain ⟨q,⟨R⟩⟩ := C.regular.exists_directImageCharts C.cover ((model {0,1}).point y) (C.finite y)
  exact ArithmeticConnection.of_push ha algebraic_zero_one C R W (h ⟨_,R.push W,rfl⟩)

theorem threePointConnections_iff : ThreePointConnections ↔
    ∀ (P : Finset ℂ), (∀ t ∈ P, IsAlgebraic ℚ t) → ∀ (r : ℕ) (V : Variation (model P) r)
      (z : Space P) (D : V.MonodromySplit (smooth P) z),
      ∃ T, FilteredLine.Presents D D.moving.variation.label T ∧ FilteredLine.Defined P T := by
  constructor
  · exact fun h _ hp _ V _ D => (h.arithmetic hp V).presentation hp D
  intro h W
  obtain ⟨z⟩ := (inferInstance : Nonempty (Space {0,1}))
  obtain ⟨D⟩ := W.V.exists_monodromySplit_smooth (smooth _) z
  exact (FilteredLine.arithmetic_iff_original D algebraic_zero_one).mp (h _ algebraic_zero_one _ W.V z D)

end
end ZilberPink.Fuchsian
