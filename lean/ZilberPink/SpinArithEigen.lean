import ZilberPink.SpinArithTangent

/-!
# No highest line of a moving ideal is invariant under a derivation moving the parameter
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

variable {J} {L : Block D.s} {a : Fin 3 → ℤ} {H : ℂ → Mat 3}

theorem not_eigen (hj : IsAtom J) (hl : Supported D J L) (hd : δ (coord i) ≠ 0)
    (hb : ∀ᶠ t in 𝓝 (coord i), L.atFrame D.moving.variation i a (H t) t)
    {u : Vec 3} (hn : u ≠ 0) (hu : u ∈ piece a (H (coord i)) 1) (c : ℂ) :
    (L.proj.l (E.raw δ i (coord i))).mulVec u + δ ∘ u ≠ c • u := by
  intro h
  let A := E.raw δ i (coord i)
  let s := L.proj.sectionMap
  have hA := (E.traceless J hl δ i).self_of_nhds
  have he : A.mulVec (s.mulVec u) + δ ∘ s.mulVec u = c • s.mulVec u := by
    change (E.raw δ i (coord i)).mulVec (L.proj.sectionMap.mulVec u) + δ ∘ L.proj.sectionMap.mulVec u = _
    rw [section_rate,mulVec_mulVec,hA.lift,←mulVec_mulVec,←mulVec_add,h,mulVec_smul]
  have hh := (E.site i).and hb
  let W := D.moving.variation
  have hf : ∀ᶠ t in 𝓝 (coord i), line P t ∈ W.patch i ∧ L.atFrame W i a (H t) t :=
    hh.mono fun _ ht => ⟨ht.1.1.2.1,ht.2⟩
  have hs : s.mulVec u ∈ step W.label (E.C.C i (coord i))⁻¹ 0 := by
    obtain ⟨ht,hp⟩ := hh.self_of_nhds
    rw [ht.1.2.2]
    exact piece_le_step (by omega) (hp.2.2.maps_piece hp.1.basis (W.polarized _ _ ht.1.2.1).basis 1 hu)
  have hv := (E.sample δ i).self_of_nhds.step_germ hd ⟨c,he⟩ hs
  apply hn
  refine block_fixed_step D J L hj hl.image hf ?_
  filter_upwards [hh,hv] with t ht hk
  rw [ht.1.1.2.2] at hk
  have hz := ht.2.2.1.maps_step (W.polarized _ _ ht.1.1.2.1).basis ht.2.1.basis 0 hk
  simpa only [s,mulVec_mulVec,L.proj.right_inv,one_mulVec] using hz

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
