import ZilberPink.BBTLegendreSlope
import ZilberPink.EllipticFactorSum
import ZilberPink.CopyOrbit

/-!
# Reindexing a Hodge basis and identifying an elliptic factor
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace ColumnOrder

variable {r : ℕ} (s : Equiv.Perm (Fin r)) (B : Mat r)

def reorder : Mat r := B.submatrix id s

theorem det_ne_zero (h : B.det ≠ 0) : (reorder s B).det ≠ 0 := by
  rw [reorder,Matrix.det_permute']
  exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign s).ne_zero) h

theorem mulVec (v : Vec r) : (reorder s B).mulVec (v ∘ s) = B.mulVec v :=
  funext fun i => Equiv.sum_comp s (fun j => B i j * v j)

theorem columns (S : Set (Fin r)) : columnSpace (reorder s B) (s ⁻¹' S) = columnSpace B S := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x ∘ s.symm,fun i hi => hx _ (by simpa using hi),?_⟩
    rw [← mulVec s B]
    congr 1
    funext i
    simp
  rintro ⟨x,hx,rfl⟩
  exact ⟨x ∘ s,fun i hi => hx _ hi,mulVec s B x⟩

variable {a b : Fin r → ℤ}

theorem pieces (he : a ∘ s = b) (p : ℤ) : piece b (reorder s B) p = piece a B p := by
  rw [← he]
  exact columns s B {i | a i = p}

theorem steps (he : a ∘ s = b) (p : ℤ) : step b (reorder s B) p = step a B p := by
  rw [← he]
  exact columns s B {i | p ≤ a i}

theorem polarized (he : a ∘ s = b) {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} (h : Polarized w a Q B) :
    Polarized w b Q (reorder s B) := by
  refine ⟨det_ne_zero s B h.basis,h.nondegenerate,h.parity,?_,?_,?_⟩
  · simpa only [pieces s B he] using h.realForm
  · simpa only [pieces s B he] using h.orthogonal
  · simpa only [pieces s B he] using h.positive

end ColumnOrder

namespace UpperCharts

def ellipticFactor (e : RationalChange 2) {a : Fin 2 → ℤ} {B : Mat 2} (hB : B.det ≠ 0)
    {τ : ℂ} (hτ : 0 < τ.im)
    (he : ∀ p, e.l.mulVec '' piece a B p = piece label (splitting τ) p) :
    Legendre.Factors.Decomposition a B (fun _ : Unit => τ) := by
  have hd := (polarized hτ).basis
  have hs := e.step_image hB hd he
  refine ⟨hB,fun _ => hτ,fun _ => MTQuotient.ofChange e,fun _ z _ => ?_,?_⟩
  · change e.l * torusOperator 1 a B z = torusOperator 1 label (splitting τ) z * e.l
    rw [← e.act_torusOperator hB hd he,RationalChange.act,mul_assoc,e.vl,mul_one]
  intro T _
  change T ∈ parabolic a B ↔ ∀ _ : Unit, e.act T ∈ parabolic label (splitting τ)
  refine ⟨fun h _ => e.maps_parabolic hs h,fun h => ?_⟩
  rw [← e.reverse_act T]
  exact e.reverse.maps_parabolic (fun p => e.reverse_image (hs p)) (h ())

end UpperCharts

end
end ZilberPink.Coordinates
