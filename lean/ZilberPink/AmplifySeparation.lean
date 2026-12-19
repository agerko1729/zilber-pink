import ZilberPink.EllipticFactorPattern
import ZilberPink.CorrespondencePointGerm
import ZilberPink.ZLBase

/-!
# A single mismatch of quadratic periods separates two varying generic classes
-/

namespace ZilberPink.Legendre.Factors

open Set Function Coordinates AffineLine PeriodSquare
noncomputable section

variable {I : Type} {D : ModelObj} {f : I → D.X → Space twice} {u : I → ℂ}
    (hf : ∀ i, D.M.RegularInCharts L (f i)) (h : Pattern f (whole D.X) u)
    {i j : I} (hi : ∃ x y, f i x ≠ f i y)

include hi h in
theorem Pattern.nonexceptional : u i ∉ exceptional := by
  obtain ⟨x,y,hn⟩ := hi
  intro he
  exact hn (coord_injective ((h.fixed i he x (mem_univ _)).trans (h.fixed i he y (mem_univ _)).symm))

include hi hf in
private theorem varies (x : D.X) : ¬ D.M.Near x (fun y => coord (f i y) = coord (f i x)) := by
  letI := L.t1
  intro he
  have hs : (whole D.X : Set D.X) ⊆ f i ⁻¹' {f i x} :=
    D.M.subset_closed_of_near (isClosed_singleton.preimage (hf i).continuous) (mem_univ x)
      (he.mono fun _ ht _ => coord_injective ht)
  obtain ⟨a,b,hn⟩ := hi
  exact hn ((show f i a = f i x from hs (mem_univ _)).trans (show f i b = f i x from hs (mem_univ _)).symm)

include hi hf h in
theorem Pattern.separate_constant (v : Space twice) (hv : ∀ x, f j x = v) : ¬ PeriodMatch (u i) (u j) := by
  intro hm
  obtain ⟨G,hr,hg⟩ := h.curve i j hm
  let U := G.hull ∩ {x | coords x 1 = coord v}
  letI : Finite U := (G.finite_slice hr 1 (coord v)).to_subtype
  letI := L.t1
  have hh (x : D.X) : edge f i j x ∈ U := ⟨hg x (mem_univ _),congrArg coord (hv x)⟩
  obtain ⟨b,hb⟩ := Cover.one_member (whole D.X).isIrreducible (fun y : U => f i ⁻¹' {y.val.fst})
    (fun _ => isClosed_singleton.preimage (hf i).continuous) (fun x _ => ⟨⟨_,hh x⟩,rfl⟩)
  obtain ⟨x,y,hn⟩ := hi
  exact hn ((show f i x = b.val.fst from hb (mem_univ _)).trans (show f i y = b.val.fst from hb (mem_univ _)).symm)

include hi hf h in
theorem Pattern.separate_varying (hj : ∃ x y, f j x ≠ f j y) {z : D.X}
    (h₁ : coord (f i z) ∈ exceptional) (h₂ : coord (f j z) ∉ exceptional) : ¬ PeriodMatch (u i) (u j) := by
  intro hm
  obtain ⟨G,hr,hg⟩ := h.curve i j hm
  let A := parameter (hf i)
  let B := parameter (hf j)
  let V := A.variation.directSum B.variation rfl
  have hd : V.data.a (whole D.X) ≤ 1 := by
    obtain ⟨y,hy,he⟩ := (V.domain_isGreatest (whole D.X)).1
    have hs : SpecialCurve G.variety := Or.inr (Or.inr ⟨G,hr,rfl⟩)
    have hu := (PeriodSquare.pair.domain_isGreatest G.variety).2 ⟨edge f i j y,hg y hy,rfl⟩
    rw [hs.domain_eq,pointRank_eq] at hu
    rw [← he]
    exact (A.pairRank_eq B y).le.trans hu
  obtain ⟨e,he⟩ := (Parameter.domain_le_one_iff_match (U:=A) (V:=B) D.smooth
    (varies hf hi z) (varies hf hj z)).mp hd
  have hz : V.pointOrbitRank z = 0 := (he.self.orbit_eq).trans ((A.rank_zero z).mpr h₁)
  exact h₂ ((B.rank_zero z).mp ((A.variation.directSum_zero_iff B.variation rfl z).mp hz).2)

end
end ZilberPink.Legendre.Factors
