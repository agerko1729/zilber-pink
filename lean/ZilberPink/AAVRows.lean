import ZilberPink.AAVProjector
import ZilberPink.ZLRows

/-!
# Moderate sections from polynomial differential rows
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates Separation
open scoped Topology
noncomputable section

variable {n b : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def padMap (n b : ℕ) : Vec b →ₗ[ℂ] Vec (n+b) where
  toFun := Fin.append (0 : Vec n)
  map_add' v w := by ext i; induction i using Fin.addCases <;> simp
  map_smul' c v := by ext i; induction i using Fin.addCases <;> simp

private theorem rows_mul_tangent (A : ℕ → Matrix (Fin b) (Fin n) (JetRing n)) (a : ℕ) (v : Vec n)
    (hv : v ∈ N.tangentSpace a) :
    (systemAt (N.rows A) x a).mulVec v = padMap n b ((systemAt A x a).mulVec v) := by
  change (systemAt (N.rows A) x a).mulVec v = Fin.append (0 : Vec n) ((systemAt A x a).mulVec v)
  ext i
  induction i using Fin.addCases with
  | left i =>
    by_cases hi : i ∈ N.s
    · have he : ∑ j, MvPolynomial.eval (x a) (MvPolynomial.pderiv j (N.p a i)) * v j = 0 := hv i hi
      simpa only [Matrix.mulVec,dotProduct,systemAt,Matrix.map_apply,rows,Fin.append_left,if_pos hi,
        Pi.zero_apply] using he
    simp [Matrix.mulVec,dotProduct,systemAt,rows,hi]
  | right i => simp only [Fin.append_right,systemAt,Matrix.mulVec,dotProduct,Matrix.map_apply,rows]

theorem section_of_rows (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x)
    {A : ℕ → Matrix (Fin b) (Fin n) (JetRing n)} (hA : LowMatrix L u A)
    {R : ℕ → E →L[ℂ] Vec b} (hR : ModerateNorm L u g R) {D : ℕ → Vec n →L[ℂ] E}
    (h : ∀ᶠ a in (L : Filter ℕ), Function.Injective (R a) ∧
      ∀ v ∈ N.tangentSpace a, R a (D a v) = (systemAt A x a).mulVec v) :
    ∃ B : ℕ → E →L[ℂ] Vec n, ModerateNorm L u g B ∧
      ∀ᶠ a in (L : Filter ℕ), (∀ v, B a v ∈ N.tangentSpace a) ∧
        ∀ v ∈ N.tangentSpace a, D a (B a (D a v)) = D a v := by
  let M := systemAt (N.rows A) x
  obtain ⟨C,hC,hc⟩ := (N.low_rows hu.2 hA).exists_section hu hm hg
  obtain ⟨P,hP,hp⟩ := N.exists_tangent_projection hu hm hg
  let Q := LinearMap.toContinuousLinearMap (padMap n b)
  let B := fun a => (P a).comp ((C a).comp (Q.comp (R a)))
  have hQ := ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := Q))
  refine ⟨B,hP.comp hu (hC.comp hu (hQ.comp hu hR)),?_⟩
  filter_upwards [hc,h] with a hc h
  refine ⟨fun _ => (hp a).1 _,fun v hv => ?_⟩
  let w := C a ((M a).mulVec v)
  have hw : (M a).mulVec (w-v) = 0 := by rw [Matrix.mulVec_sub,show (M a).mulVec w = _ from hc v,sub_self]
  obtain ⟨ht,he⟩ := N.kernel_rows hw
  have ht' : w ∈ N.tangentSpace a := by
    rw [← sub_add_cancel w v]
    exact (N.tangentSpace a).add_mem ht hv
  have hb : B a (D a v) = w := by
    change P a (C a (padMap n b (R a (D a v)))) = w
    rw [h.2 v hv,← N.rows_mul_tangent A a v hv]
    exact (hp a).2 w ht'
  rw [hb]
  apply h.1
  rw [h.2 _ ht',h.2 _ hv]
  rwa [Matrix.mulVec_sub,sub_eq_zero] at he

end
end ZilberPink.Precision.Locus.MaximalSystem
