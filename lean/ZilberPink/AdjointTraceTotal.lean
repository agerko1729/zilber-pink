import ZilberPink.AdjointTraceSpread

/-!
# A virtual tensor subquotient of any total representation has both moving extensions
-/

namespace ZilberPink.Coordinates.FaithfulSpread

open Set Arithmetic Tannakian
noncomputable section

variable {A : ModelObj} {z : A.X} (D : FaithfulSpread A z) {r s : ℕ}
    (V : Variation A.M r) (ρ : D.total →* Mat s)

private theorem fg_orbit_total_entry (k : Tannakian.Index s) :
    (Submodule.span ℂ (traceOrbit D.splitExact.conjugation
      (entry (ρ.comp D.toPointedSpread.fiberLoops) k))).FG := by
  let τ := ρ.comp D.toPointedSpread.fiberLoops
  let W := Submodule.span ℂ (range (entry τ))
  have hW : W.FG := Submodule.fg_span (finite_range _)
  refine hW.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨b,rfl⟩
  let X := fun g => τ (if k.1 then g else g⁻¹)
  have hX (i j : Fin s) : (fun g => X g i j) ∈ W :=
    Submodule.subset_span (mem_range_self (k.1,i,j))
  change entry τ k ∘ (D.splitExact.conjugation b).toMonoidHom ∈ W
  rw [← entry_comp]
  have he : entry (τ.comp (D.splitExact.conjugation b).toMonoidHom) k =
      fun g => (ρ b * X g * ρ b⁻¹) k.2.1 k.2.2 := by
    funext g
    change ρ (D.toPointedSpread.fiberLoops (D.splitExact.conjugation b (if k.1 then g else g⁻¹))) _ _ = _
    rw [D.splitExact.conjugation_val,map_mul,map_mul]
    rfl
  rw [he]
  exact sandwich_mem W X hX _ _ _ _

theorem finite_of_total_restriction (H : Subgroup (A.M.Loops z)) (hi : H.FiniteIndex)
    (hf : matrixTrace ((V.piMatrices (A.M.point z)).comp H.subtype) ∈
      coefficients ((ρ.comp D.toPointedSpread.fiberLoops).comp H.subtype)) : D.FiniteTraceOrbit V := by
  let α := D.splitExact.conjugation
  let τ := V.piMatrices (A.M.point z)
  let σ := fun _ : Unit => ρ.comp D.toPointedSpread.fiberLoops
  let m := H.index.factorial
  have hm (g : A.M.Loops z) : g^m ∈ H :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero g (fun _ hn hl => Nat.dvd_factorial hn hl)
  have hp := powerTrace_mem_of_restriction σ τ H hm (coefficients_le_joint _ () hf)
  have ht : (Submodule.span ℂ (traceOrbit α (powerTrace m τ))).FG := by
    refine fg_orbit_adjoin α ?_ hp
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact D.fg_orbit_total_entry ρ j
  let R := fun b => τ.comp (α b).toMonoidHom
  have he : (range fun b => powerTrace m (R b)) = traceOrbit α (powerTrace m τ) := by
    unfold traceOrbit
    congr 1
    funext b g
    change (τ (α b (g^m))).trace = _
    rw [map_pow]
    rfl
  rw [← he] at ht
  obtain ⟨S,hS,hg⟩ := A.M.finite_alphabet A.smooth (A.M.point z)
  apply (D.finite_iff_complex V).mpr
  exact finite_characters_of_power R (Nat.factorial_pos H.index) ht (MonoidHom.id _)
    (fun _ _ h => funext h) hS hg

theorem extensions_of_total_virtual_tensor (E : V.MonodromySplit A.smooth z)
    (h : VirtuallyTensorSubquotient (ρ.comp D.toPointedSpread.fiberLoops) (V.piMatrices (A.M.point z))) :
    D.HasRationalExtension E ∧ D.HasDyadicExtension E := by
  obtain ⟨H,hi,hf⟩ := h
  exact D.extensions_of_finite_orbit E (D.finite_of_total_restriction V ρ H hi hf.character_mem)

end
end ZilberPink.Coordinates.FaithfulSpread
