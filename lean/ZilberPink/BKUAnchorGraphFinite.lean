import ZilberPink.BKUAnchorNormFinite
import ZilberPink.EASaturation

/-!
# Finitely many restrictions of nearby integral changes

Bound the Weil length of each column of an integral basis of
a rational subspace. A single restriction of the integral changes
to the subspace then recurs arbitrarily near the limit.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Set Filter Tensor
open scoped Topology ComplexOrder
noncomputable section

variable {B : ModelObj} {r : ℕ} (W : Variation B.M r) {x t : B.X}

theorem frequently_same_restriction {R : Submodule ℂ (Vec r)}
    (hR : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ R → σ ∘ v ∈ R) {P : B.X → RationalChange r → Prop}
    (h : ∃ᶠ b in 𝓝 (B.M.point x), ∃ e : RationalChange r, e.integral ∧ P (B.M.value b) e ∧
      ∀ v ∈ R, (W.anchorNorm x (B.M.value b) 0 (e.l.mulVec v)).1 = (W.anchorNorm t t 0 v).1) :
    ∃ e : RationalChange r, e.integral ∧ (∃ a, P a e) ∧
      ∃ᶠ b in 𝓝 (B.M.point x), ∃ d : RationalChange r,
        P (B.M.value b) d ∧ ∀ v ∈ R, d.l.mulVec v = e.l.mulVec v := by
  classical
  obtain ⟨s,A,L,_,hA⟩ := exists_integral_embedding R hR
  let C := A.map (Int.castRingHom ℂ)
  let v := fun j i => C i j
  have hv (j : Fin s) : v j ∈ R := by
    rw [←hA]
    refine ⟨Pi.single j 1,?_⟩
    change C.mulVec (Pi.single j 1) = v j
    rw [mulVec_single_one]
    rfl
  have hi (j : Fin s) : IntegralVec (v j) := fun i => ⟨A i j,rfl⟩
  have hb (j : Fin s) : ∃ F : Finset (Vec r), ∀ᶠ b in 𝓝 (B.M.point x),
      ∀ u, IntegralVec u → (W.anchorNorm x (B.M.value b) 0 u).1 ≤ (W.anchorNorm t t 0 (v j)).1 → u ∈ F := by
    have hc := W.continuousAt_anchorForm x
    obtain ⟨F,_,hF⟩ := MetricCompact.finite_integral_near (S:=univ)
      (fun i k => (continuousAt_pi.mp (continuousAt_pi.mp hc i) k).continuousWithinAt)
      (weil_posDef (W.polarized x x (W.covers x))) (W.anchorNorm t t 0 (v j)).1
    rw [nhdsWithin_univ] at hF
    exact ⟨F,hF⟩
  choose F hF using hb
  let I := (j : Fin s) → ↥(F j)
  have hrec : ∃ᶠ b in 𝓝 (B.M.point x), ∃ a : I, ∃ e : RationalChange r,
      e.integral ∧ P (B.M.value b) e ∧ ∀ j, e.l.mulVec (v j) = (a j).val := by
    refine (h.and_eventually (eventually_all.mpr hF)).mono ?_
    rintro b ⟨⟨e,he,hp,hn⟩,hf⟩
    have hh (j : Fin s) : e.l.mulVec (v j) ∈ F j := hf j _ ((hi j).mulVec he.1) (hn _ (hv j)).le
    exact ⟨fun j => ⟨_,hh j⟩,e,he,hp,fun _ => rfl⟩
  obtain ⟨a,ha⟩ := frequently_exists.mp hrec
  obtain ⟨_,e,he,hpe,he'⟩ := ha.exists
  refine ⟨e,he,⟨_,hpe⟩,ha.mono ?_⟩
  rintro b ⟨d,_,hp,hd⟩
  have hcols : d.l * C = e.l * C := by
    ext i j
    exact congrFun ((hd j).trans (he' j).symm) i
  refine ⟨d,hp,?_⟩
  intro u hu
  obtain ⟨w,rfl⟩ := hA.ge hu
  change d.l.mulVec (C.mulVec w) = e.l.mulVec (C.mulVec w)
  rw [mulVec_mulVec,mulVec_mulVec,hcols]

end
end ZilberPink.Coordinates.Variation
