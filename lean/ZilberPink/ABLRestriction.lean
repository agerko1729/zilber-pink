import ZilberPink.ABLEvaluations
import ZilberPink.ABLLocus
import ZilberPink.ABFGroup

/-!
# Restricting complex group polynomials to integral points

Degree is preserved when passing between flat coordinates
and pairs of matrix indices. Polynomial density identifies
functions on the complex group with functions on the samples.
-/

namespace ZilberPink.RationalLocus

open Set Module MvPolynomial Coordinates Coordinates.Jets DyadicOrbit.MatrixRows
noncomputable section

variable {r : ℕ} {J : Type} (T : J → Square ℤ r) (d : ℕ) {G : Set (Mat r)}

private theorem pack_coordinates (B : Mat r) :
    EndHodge.pack B ∘ finProdFinEquiv = coordinates B :=
  funext fun i => EndHodge.pack_index B i.1 i.2

theorem finrank_groupPolynomials (hT : ∀ j, (T j).map (Int.castRingHom ℂ) ∈ G)
    (hG : G ⊆ frameClosure (range (fun j => (T j).map (Int.castRingHom ℂ)))) :
    finrank ℂ (groupPolynomials G d) = finrank ℂ (functions (fun j => coordinates (T j)) d ℂ) := by
  let f : J → G := fun j => ⟨_,hT j⟩
  let L := (LinearMap.pi fun j => LinearMap.proj (R := ℂ) (φ := fun _ : G => ℂ) (f j)).comp
    (groupPolynomials G d).subtype
  have hl : L.range = functions (fun j => coordinates (T j)) d ℂ := by
    apply le_antisymm
    · rintro _ ⟨p,rfl⟩
      obtain ⟨q,hq,he⟩ := exists_polynomial G p
      refine ⟨rename finProdFinEquiv.symm q,(mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_rename_le _ _).trans hq),funext fun j => ?_⟩
      change eval (coordinates (f j).val) (rename finProdFinEquiv.symm q) = p.val (f j)
      rw [eval_rename]
      exact he (f j)
    rintro _ ⟨q,hq,rfl⟩
    let p := rename finProdFinEquiv q
    have hp : evaluateOn G p ∈ groupPolynomials G d :=
      ⟨p,(mem_restrictTotalDegree _ _ _).mpr
        ((totalDegree_rename_le _ _).trans ((mem_restrictTotalDegree _ _ _).mp hq)),rfl⟩
    refine ⟨⟨_,hp⟩,funext fun j => ?_⟩
    change eval (EndHodge.pack (f j).val) (rename finProdFinEquiv q) = eval (coordinates (f j).val) q
    rw [eval_rename,pack_coordinates]
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    refine bot_unique fun p hp => ?_
    obtain ⟨q,_,he⟩ := exists_polynomial G p
    refine Subtype.ext (funext fun B => ?_)
    change p.val B = 0
    rw [← he]
    change eval (coordinates B.val ∘ finProdFinEquiv.symm) q = 0
    rw [← eval_rename]
    apply (hG B.property).2
    rintro _ ⟨j,rfl⟩
    change eval (coordinates (f j).val) (rename finProdFinEquiv.symm q) = 0
    rw [eval_rename]
    exact (he (f j)).trans (congrFun hp j)
  rw [← hl]
  exact (LinearEquiv.ofInjective L hi).finrank_eq

end
end ZilberPink.RationalLocus
