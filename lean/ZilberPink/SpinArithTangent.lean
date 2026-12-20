import ZilberPink.SpinArithInner
import ZilberPink.SpinDriftStep

/-!
# Projecting the field variation of a holomorphic highest vector to an ideal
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

variable {L : Block D.s} {a : Fin 3 → ℤ} {H : ℂ → Mat 3} {v : ℂ → Vec 3}

theorem section_rate (δ : ArithmeticDerivation) (u : Vec 3) :
    δ ∘ L.proj.sectionMap.mulVec u = L.proj.sectionMap.mulVec (δ ∘ u) := by
  have hr (j k) : δ (L.proj.sectionMap j k) = 0 := by
    obtain ⟨q,hq⟩ := rational_of_fixed (x:=L.proj.sectionMap j k)
      (fun σ => congrFun (congrFun (L.proj.rational_section σ) j) k)
    rw [←hq];exact δ.kills (isAlgebraic_algebraMap q)
  ext j
  simp only [Function.comp_apply,mulVec,dotProduct,map_sum,δ.leibniz,hr,mul_zero,add_zero,smul_eq_mul]

theorem section_step (hf : ∀ᶠ t in 𝓝 (coord i), L.atFrame D.moving.variation i a (H t) t ∧ v t ∈ piece a (H t) 1) :
    ∀ᶠ t in 𝓝 (coord i), L.proj.sectionMap.mulVec (v t) ∈ step D.moving.variation.label (E.C.C i t)⁻¹ 1 := by
  filter_upwards [hf,E.site i] with t ht hu
  rw [hu.1.2.2]
  exact piece_le_step le_rfl (ht.1.2.2.maps_piece ht.1.1.basis (D.moving.variation.polarized _ _ hu.1.2.1).basis 1 ht.2)

theorem tangent (δ : ArithmeticDerivation) (ha : AnalyticAt ℂ v (coord i)) (hn : v (coord i) ≠ 0)
    (hs : Shape a) (hf : ∀ᶠ t in 𝓝 (coord i), L.atFrame D.moving.variation i a (H t) t ∧ v t ∈ piece a (H t) 1) :
    ∃ c : ℂ, (L.proj.l (E.raw δ i (coord i))).mulVec (v (coord i)) +
      (δ ∘ v (coord i) - δ (coord i) • deriv v (coord i)) = c • v (coord i) := by
  let T := L.proj.sectionMap.mulVecLin.toContinuousLinearMap
  have he := (E.sample δ i).self_of_nhds.step_velocity ((T.analyticAt _).comp ha) (E.section_step hf)
  have hd := (T.hasFDerivAt.comp_hasDerivAt _ ha.differentiableAt.hasDerivAt).deriv
  have ht := (E.site i).self_of_nhds.1
  rw [ht.2.2,hd] at he
  have hk := hf.self_of_nhds
  have hm := hk.1.2.1.maps_step (D.moving.variation.polarized _ _ ht.2.1).basis hk.1.1.basis 1 he
  change L.proj.q.mulVec ((E.raw δ i _).mulVec (L.proj.sectionMap.mulVec _) +
    (δ ∘ L.proj.sectionMap.mulVec _ - _ • L.proj.sectionMap.mulVec _)) ∈ _ at hm
  rw [section_rate,mulVec_add,mulVec_sub,mulVec_smul] at hm
  simp only [mulVec_mulVec,L.proj.right_inv,one_mulVec,←Matrix.mul_assoc] at hm
  exact highest_multiple hk.1.1 hs hn hk.2 hm

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
