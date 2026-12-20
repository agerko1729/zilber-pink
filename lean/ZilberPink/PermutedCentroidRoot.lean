import ZilberPink.PermutedCentroidScalar

/-!
# Detecting a rank-six splitting by one rational characteristic root
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

def Separator (T : Mat D.s) : Prop :=
  RatMat T ∧ Centroid D T ∧ ∀ c : ℂ, T ≠ c • 1

variable {D J} {T : Mat D.s}

theorem Separator.separates (h : Separator D T) {a b : ℂ}
    (ha : ∀ u ∈ D.idealCoordinates J, T.mulVec u = a • u)
    (hb : ∀ u ∈ D.idealCoordinates J.killingCompl, T.mulVec u = b • u) : a ≠ b := by
  rintro rfl
  exact h.2.2 a (ext_ideal D J (fun u hu => by rw [ha _ hu,smul_mulVec,one_mulVec])
    (fun u hu => by rw [hb _ hu,smul_mulVec,one_mulVec]))

theorem Separator.defined_of_scalar (h : Separator D T) (hs : D.s = 6) (hJ : IsAtom J) {q : ℚ}
    (ha : ∀ u ∈ D.idealCoordinates J, T.mulVec u = (q:ℂ) • u) : Defined (D.idealCoordinates J) := by
  obtain ⟨b,hb⟩ := h.2.1.scalar_on_atom (compl_atom D J hs hJ)
  intro σ
  rcases takes_or D J hJ σ with h₁|h₁
  · exact h₁
  exfalso
  obtain ⟨v,hv,hn⟩ := atom_nonzero hJ
  have hk : σ ∘ v ≠ 0 := by
    intro hh
    exact hn (funext fun i => σ.injective ((congrFun hh i).trans (map_zero σ).symm))
  have he := h.1.act (ha _ hv) σ
  rw [map_ratCast,hb _ (h₁ _ hv)] at he
  exact h.separates ha hb (smul_left_injective ℂ hk he.symm)

theorem Separator.det_zero (h : Separator D T) (hs : D.s = 6) {q : ℚ}
    (he : (T - (q:ℂ) • 1).det = 0) : ∃ K, IsAtom K ∧ Defined (D.idealCoordinates K) := by
  obtain ⟨J,hJ⟩ := exists_atom D (by omega)
  have hK := compl_atom D J hs hJ
  obtain ⟨a,ha⟩ := h.2.1.scalar_on_atom hJ
  obtain ⟨b,hb⟩ := h.2.1.scalar_on_atom hK
  by_cases ea : a = (q:ℂ)
  · exact ⟨J,hJ,h.defined_of_scalar hs hJ (ea ▸ ha)⟩
  by_cases eb : b = (q:ℂ)
  · exact ⟨J.killingCompl,hK,h.defined_of_scalar hs hK (eb ▸ hb)⟩
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have ht : v ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
    rw [ideal_sup_complement]; trivial
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp ht
  rw [mulVec_add] at hz
  simp only [sub_mulVec,smul_mulVec,one_mulVec,ha _ hu,hb _ hw,←sub_smul] at hz
  have hn : (a-(q:ℂ)) • u ∈ D.idealCoordinates J ⊓ D.idealCoordinates J.killingCompl := by
    refine ⟨(D.idealCoordinates J).smul_mem _ hu,?_⟩
    rw [eq_neg_of_add_eq_zero_left hz]
    exact (D.idealCoordinates J.killingCompl).neg_mem ((D.idealCoordinates J.killingCompl).smul_mem _ hw)
  rw [(coordinates_compl D J).inf_eq_bot,Submodule.mem_bot] at hn
  rw [hn,zero_add] at hz
  have h₁ := (smul_eq_zero.mp hn).resolve_left (sub_ne_zero.mpr ea)
  have h₂ := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr eb)
  exact (hv (by rw [h₁,h₂,zero_add])).elim

theorem Separator.root_iff (h : Separator D T) (hs : D.s = 6) :
    (∃ q : ℚ, (T - (q:ℂ) • 1).det = 0) ↔ ¬ Nonempty (Multiplier D) := by
  rw [no_multiplier_iff D hs]
  refine ⟨fun ⟨_,he⟩ => h.det_zero hs he,?_⟩
  rintro ⟨J,hJ,hg⟩
  obtain ⟨q,hq⟩ := h.2.1.rat_scalar h.1 hJ hg
  obtain ⟨v,hv,hv'⟩ := atom_nonzero hJ
  refine ⟨q,Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv',?_⟩⟩
  rw [sub_mulVec,smul_mulVec,one_mulVec,hq _ hv,sub_self]

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
