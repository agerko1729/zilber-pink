import ZilberPink.PermutedBlocksIdentify

/-!
# Two ternary blocks with possible permutation on overlaps
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

theorem exists_blocks (hs : D.s = 6) (hJ : IsAtom J) (hr : Defined (D.idealCoordinates J)) :
    ∃ B : Blocks D.moving.variation (Fin 2), ∀ i, ∃ K, IsAtom K ∧ Supported D K (B.part i) := by
  let K := J.killingCompl
  have hK : IsAtom K := compl_atom D J hs hJ
  have hk : K.killingCompl = J := double_compl D J hs hJ
  have hdim : finrank ℂ (D.idealCoordinates J) = finrank ℂ (D.idealCoordinates K) :=
    (atom_three D J (by omega) hJ).trans (atom_three D K (by omega) hK).symm
  obtain ⟨L,hL⟩ := exists_supported D J hs hJ hr
  obtain ⟨T,hT⟩ := exists_supported D K hs hK (compl_defined D J hr)
  have ha (u : Vec D.s) (hu : u ∈ D.idealCoordinates J) : T.proj.q.mulVec u = 0 := by
    apply hT.kills
    rwa [hk]
  have hb (u : Vec D.s) (hu : u ∈ D.idealCoordinates K) : L.proj.q.mulVec u = 0 := hL.kills u hu
  have hab : L.proj.q * T.proj.sectionMap = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun u => ?_
    rw [←mulVec_mulVec,hb _ (hT.lands u),zero_mulVec]
  have hba : T.proj.q * L.proj.sectionMap = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun u => ?_
    rw [←mulVec_mulVec,ha _ (hL.lands u),zero_mulVec]
  let g : Fin 2 → Block D.s := ![L,T]
  have hd : ∀ i j, i ≠ j → (g i).proj.q * (g j).proj.sectionMap = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hab
    · exact hba
    · exact (hij rfl).elim
  have ht : ∑ j, (g j).proj.sectionMap * (g j).proj.q = 1 := by
    rw [Fin.sum_univ_two]
    change L.proj.sectionMap * L.proj.q + T.proj.sectionMap * T.proj.q = 1
    refine Matrix.ext_iff_mulVec.mpr fun u => ?_
    have hu : u ∈ D.idealCoordinates J ⊔ D.idealCoordinates K := by
      rw [ideal_sup_complement]; trivial
    obtain ⟨a,h₁,b,h₂,rfl⟩ := Submodule.mem_sup.mp hu
    rw [add_mulVec,one_mulVec,←mulVec_mulVec,←mulVec_mulVec,mulVec_add L.proj.q,
      mulVec_add T.proj.q,ha _ h₁,hb _ h₂,zero_add,add_zero,hL.fixes h₁,hT.fixes h₂]
  have hc : ∀ i i' x (hi : x ∈ D.moving.variation.patch i) (hi' : x ∈ D.moving.variation.patch i') k,
      ∃ j e, (g j).Identifies (g k) (D.moving.variation.transition hi' hi) e := by
    intro i i' x hi hi' k
    have hR := transition_bracket D hi' hi
    rcases FrickeIdeal.atom_dichotomy D J hJ hR with h|h
    · have he := exchange D J J hR rfl h
      fin_cases k
      · exact ⟨0,hL.identifies hL hi' hi rfl h⟩
      · exact ⟨1,hT.identifies hT hi' hi rfl he⟩
    · have he := exchange D J K hR hdim h
      rw [hk] at he
      fin_cases k
      · exact ⟨1,hT.identifies hL hi' hi hdim.symm he⟩
      · exact ⟨0,hL.identifies hT hi' hi hdim h⟩
  refine ⟨⟨g,hd,ht,hc⟩,fun i => ?_⟩
  fin_cases i
  · exact ⟨J,hJ,hL⟩
  · exact ⟨K,hK,hT⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
