import ZilberPink.AVSSpan
import ZilberPink.AVSCoordinates
import ZilberPink.ATMatrixSpan

/-!
# The Betti square identifies the geometric matrix span

The integral loop matrices span the same square space
over every coefficient field of characteristic zero.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) (K : Type*) [Field K] [CharZero K]
    (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)

include hR

theorem encodeInt_spans :
    Submodule.span K (range fun j i => (B.encodeInt (R j) i : K)) = ⊤ := by
  apply integral_span_top
  let U := Submodule.span ℂ (range fun j i => (B.encodeInt (R j) i : ℂ))
  have h : V.loopSpan z ≤ U.comap B.encode := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨e,he,rfl⟩
    let j : V.monodromyGroup z := ⟨e,he⟩
    change B.encodeField ℂ j.val.l ∈ U
    rw [← hR j, B.encodeField_cast]
    exact Submodule.subset_span (mem_range_self j)
  apply top_unique
  intro x _
  obtain ⟨T, ht, rfl⟩ := B.encode_surj x
  exact h ht

omit [CharZero K] in
theorem decodeField_encodeField {T : Square K r}
    (h : T ∈ Submodule.span K (range fun j => (R j).map (Int.castRingHom K))) :
    B.decodeField K (B.encodeField K T) = T := by
  induction h using Submodule.span_induction with
  | mem T h =>
    obtain ⟨j,rfl⟩ := h
    have he : (R j).map (Int.castRingHom ℂ) ∈ V.loopSpan z := by
      rw [hR j]
      exact Submodule.subset_span ⟨_,j.property,rfl⟩
    rw [B.encodeField_cast, B.decodeField_cast, B.decodeInt_encodeInt he]
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
  | smul _ _ _ ha => rw [map_smul, map_smul, ha]

theorem encodeField_surj (x : Fin B.s → K) :
    ∃ T ∈ Submodule.span K (range fun j => (R j).map (Int.castRingHom K)), B.encodeField K T = x := by
  let S := Submodule.span K (range fun j => (R j).map (Int.castRingHom K))
  have he : (Submodule.span K (range fun j i => (B.encodeInt (R j) i : K))) ≤ S.map (B.encodeField K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨_, Submodule.subset_span (mem_range_self j), B.encodeField_cast K (R j)⟩
  rw [B.encodeInt_spans K R hR] at he
  exact he (Submodule.mem_top : x ∈ ⊤)

theorem encodeField_decodeField (x : Fin B.s → K) : B.encodeField K (B.decodeField K x) = x := by
  obtain ⟨T, ht, rfl⟩ := B.encodeField_surj K R hR x
  rw [B.decodeField_encodeField K R hR ht]

theorem range_decodeField :
    (B.decodeField K).range = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)) := by
  apply le_antisymm
  · rintro T ⟨x, rfl⟩
    obtain ⟨A, ha, rfl⟩ := B.encodeField_surj K R hR x
    rwa [B.decodeField_encodeField K R hR ha]
  exact fun _ h => ⟨_, B.decodeField_encodeField K R hR h⟩

variable {K} {Γ : Type*} [Group Γ] {N : Subgroup Γ} (σ : N →* Square K r)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))

noncomputable def matrixSpanEquiv : matrixSpan σ ≃ₗ[K] (Fin B.s → K) where
  toLinearMap := (B.encodeField K).comp (matrixSpan σ).val.toLinearMap
  invFun x := ⟨B.decodeField K x, by
    change _ ∈ (matrixSpan σ).toSubmodule
    rw [matrixSpan_eq, he, ← B.range_decodeField K R hR]
    exact ⟨x,rfl⟩⟩
  left_inv T := by
    apply Subtype.ext
    apply B.decodeField_encodeField K R hR
    rw [← he, ← matrixSpan_eq]
    exact T.property
  right_inv := B.encodeField_decodeField K R hR

theorem matrixSpanEquiv_apply (T : matrixSpan σ) :
    B.matrixSpanEquiv R hR σ he T = B.encodeField K T.val := rfl

theorem matrixSpanEquiv_symm_apply (x : Fin B.s → K) :
    ((B.matrixSpanEquiv R hR σ he).symm x).val = B.decodeField K x := rfl

end ZilberPink.Coordinates.Variation.SquareSpan
