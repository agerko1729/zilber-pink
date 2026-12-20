import ZilberPink.BKUDetectorShort
import ZilberPink.MeasuredDetectorHeight

/-!
# Heights from the short invariant vectors of one detector

In weight zero it suffices to measure the tensor representation
of a single line detector. Its vector itself can have large entries.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open Set

variable {r m k : ℕ} {a : Fin r → ℤ} {B : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℝ}

def HasShortDetector (G : Set (Mat r)) (m k : ℕ) (H : ℝ) : Prop :=
  ∃ D : LineDetector G, D.m ≤ m ∧ D.k ≤ k ∧ Short G D.m D.k H

theorem hasShortDetector_of_formats (hB : B.det ≠ 0)
    (h : let t := basisFormats r (MatrixWords.characterDegree 0 a)
      ∀ j ≤ t.2, Short (pointGroup 0 a B) t.1 j H) :
    let t := basisFormats r (MatrixWords.characterDegree 0 a)
    HasShortDetector (pointGroup 0 a B) t.1 t.2 H := by
  obtain ⟨D,hm,hk⟩ := exists_detector_in_basisFormats (w := 0) (a := a) hB
  exact ⟨D,hm.le,hk,by rw [hm]; exact h D.k hk⟩

theorem Short.small_detector (hB : Polarized 0 a Q B) (D : LineDetector (pointGroup 0 a B))
    (h : Short (pointGroup 0 a B) D.m D.k H) :
    ∃ d : LineDetector (pointGroup 0 a B), d.m = D.m ∧ d.k = 3*D.k ∧ ∀ i, ‖d.v i‖ ≤ H := by
  obtain ⟨n,b,hi,hb,he⟩ := h.exists_family
  have hn : n ≤ Fintype.card (Word r D.m D.k) := by
    simpa only [Fintype.card_fin,Module.finrank_pi] using hi.fintype_card_le_finrank
  have hv : D.v ∈ hodgeVectors 0 a B D.m D.k 0 :=
    ⟨D.integral,D.balanced_of_torus hB (torus_le_pointGroup _ _ _),fun _ _ => zero_mul _⟩
  have hf := ((hodge_iff_fixed hB.basis D.v).mp hv).2
  obtain ⟨d,hm,hk,hd⟩ := D.exists_stack hn b (fun i => (hb i).1) (fun i => (hb i).2.2)
    (he D.v D.integral hf) (fun T hT => ⟨1,one_ne_zero,fun i => ((hb i).2.1 T hT).trans (one_smul _ _).symm⟩)
  exact ⟨d,hm,by omega,hd⟩

theorem polynomial_height (a : Fin r → ℤ) (m k : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r), Polarized 0 a Q B →
      ∀ H : ℝ, 0 ≤ H → HasShortDetector (pointGroup 0 a B) m k H →
        (pointBasisHeight 0 a B : ℝ) ≤ C * (1 + H)^N := by
  obtain ⟨C,N,hC,h⟩ := uniform_pointHeight_of_detector 0 a m (3*k)
  refine ⟨C,N,hC,?_⟩
  rintro Q B hB H hH ⟨D,hm,hk,hs⟩
  obtain ⟨d,hm',hk',hd⟩ := hs.small_detector hB D
  exact h Q B hB d (hm'.le.trans hm) (hk'.le.trans (Nat.mul_le_mul_left _ hk)) H hH hd

end ZilberPink.Coordinates.Tensor.BKUDetector
