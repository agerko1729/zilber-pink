import ZilberPink.SpinFieldLocal
import ZilberPink.LieDescentFlat
import ZilberPink.LieDescentLocal
import ZilberPink.ABATorus
import ZilberPink.AVEmbedding

/-!
# Horizontal endomorphisms of a full ternary system preserve the highest line
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {C : Realization V A}

open Infinitesimal
open Rotation FiniteMonodromy

variable {i : Space P} {j : Fin 3} {B : ℂ → Mat 3}

theorem top_proportional {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {H : Mat 3}
    (h : Polarized 0 a Q H) (hs : Shape a) {v u : Vec 3} (hn : v ≠ 0)
    (hv : v ∈ piece a H 1) (hu : u ∈ piece a H 1) : ∃ c : ℂ, u = c • v := by
  obtain ⟨J⟩ := exists_indices h hs
  obtain ⟨hi,hj,hk⟩ := J.top h.basis hn hv
  let c := component H J.i u / component H J.i v
  have hz := (mem_columns h.basis _ _).mp hu
  refine ⟨c,J.ext_vec h.basis ?_ ?_ ?_⟩
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hi]
  · rw [map_smul,hj,smul_zero]
    exact hz J.j (by simp [J.hj])
  rw [map_smul,hk,smul_zero]
  exact hz J.k (by simp [J.hk])

theorem horizontal_hodge (C : Realization V A) (hB : Horizontal P A A B)
    (hw : V.weight = 0) (hf : V.FullMonodromyLie (smooth P) i) :
    WeightZeroMap (C.bettiEnd B i) V.label (V.H i i) V.label (V.H i i) := by
  have ht (T : Mat 3) (ht : T ∈ V.algebraicMonodromy i) : T * C.bettiEnd B i = C.bettiEnd B i * T := by
    refine Arithmetic.commutes_on_span _ ?_ (MatrixWords.affine_mem_span ht.2)
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    exact (Variation.transport_end_of_local (C.bettiEnd_flat hB) γ).symm
  intro t ht'
  have he := ht _ (hf.torus_le_at i (torusOperator_mem _ _ _ (V.polarized i i (V.covers i)).basis ht'))
  rw [hw] at he
  exact he.symm

theorem horizontal_ray (C : Realization V A) (hB : Horizontal P A A B)
    (hw : V.weight = 0) (hf : V.FullMonodromyLie (smooth P) i)
    (hs : Shape V.label) {v : Vec 3} (hn : v ≠ 0) (hv : v ∈ piece V.label (V.H i i) 1) :
    ∃ c : ℂ, (C.bettiEnd B i).mulVec v = c • v := by
  have h := V.polarized i i (V.covers i)
  rw [hw] at h
  exact top_proportional h hs hn hv ((horizontal_hodge C hB hw hf).maps_piece h.basis h.basis 1 hv)

end
end ZilberPink.Fuchsian.SpinSquare.PointField
