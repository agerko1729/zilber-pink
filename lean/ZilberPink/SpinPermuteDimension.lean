import ZilberPink.SpinPermuteCoordinates
import ZilberPink.SpinPermuteRoots
import ZilberPink.AffinePrincipalDimension
import ZilberPink.GenericSubmersion

/-! A finite algebraic cover of a hypersurface germ has a divisor through its center. -/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)

private theorem large_image {B : ModelObj} {n : ℕ} {F : B.X → Vec n} {Y : Subvariety B.X}
    (hF : ∀ x, B.M.GermAnalytic F x) (hn : ¬ IsMeagre (F '' (Y : Set B.X))) : (n:ℤ) ≤ sdim Y := by
  obtain ⟨x,_,_,L,h⟩ := B.M.exists_generic_submersion B.smooth (Y:=Y) (U:=univ)
    isOpen_univ (fun y _ => hF y) (by rwa [inter_univ]) isClosed_empty Y.isIrreducible.nonempty.not_subset_empty
  have he := LinearMap.finrank_le_finrank_of_surjective (f:=(fderiv ℂ (F ∘ L.g) 0).toLinearMap) h
  simp only [Module.finrank_pi,Fintype.card_fin] at he
  exact Int.ofNat_le.mpr he

private theorem exists_large {p : PrimeChart.Pol (d+1)} (hp : p ≠ 0)
    {S : Set (Subvariety (obj p hp).X)} (hc : S.Countable)
    {f : (obj p hp).X → ℂ} {x : (obj p hp).X} (hf : (obj p hp).M.GermAnalytic f x) (hx : f x = 0)
    (h : (obj p hp).M.Near x (fun y => f y = 0 → y ∈ locus S)) : ∃ Y ∈ S, (d:ℤ) ≤ sdim Y := by
  let B := obj p hp
  obtain ⟨g,hg,he⟩ := germ_formula (p:=p) hf
  have hv : ∀ᶠ y in 𝓝 (vec p x), g y = 0 → y ∈ vec p '' locus S := by
    filter_upwards [to_vec (he.and h)] with v hv hz
    obtain ⟨y,rfl,hy,hy'⟩ := hv
    exact ⟨y,hy' (hy.trans hz),rfl⟩
  obtain ⟨F,hF,ho⟩ := projects_onto_open hg (he.self.symm.trans hx) hv
  let G := F ∘ vec p
  have hh : ¬ IsMeagre (⋃ Y ∈ S, G '' (Y : Set B.X)) := by
    rw [←image_iUnion₂]
    obtain ⟨U,hU,hopen,h₀⟩ := mem_nhds_iff.mp ho
    rw [←image_comp] at hU
    exact fun h => not_isMeagre_of_isOpen hopen ⟨0,h₀⟩ (h.mono hU)
  obtain ⟨Y,hY,hn⟩ := exists_of_not_isMeagre_biUnion hc hh
  exact ⟨Y,hY,large_image (B:=B) (fun y => (germ_vec (p:=p) y).comp (hF _)) hn⟩

theorem incident_divisor {F : Finset (Subvariety (obj p hp).X)} (hn : whole (obj p hp).X ∉ F)
    {f : (obj p hp).X → ℂ} {x : (obj p hp).X} (hf : (obj p hp).M.GermAnalytic f x) (hx : f x = 0)
    (h : (obj p hp).M.Near x (fun y => f y = 0 → ∃ Y ∈ F, y ∈ (Y : Set (obj p hp).X))) :
    ∃ Y ∈ F, sdim Y + 1 = d ∧ x ∈ (Y : Set (obj p hp).X) := by
  classical
  let B := obj p hp
  let S := {Y ∈ (F : Set (Subvariety B.X)) | x ∈ (Y : Set B.X)}
  have hS : S.Finite := F.finite_toSet.subset (fun _ h => h.1)
  have hh : ∃ Y ∈ S, (d:ℤ) ≤ sdim Y + 1 := by
    cases d with
    | zero =>
      obtain ⟨Y,hY,hy⟩ := h.self hx
      exact ⟨Y,⟨hY,hy⟩,add_nonneg (Int.natCast_nonneg _) zero_le_one⟩
    | succ d =>
      have hc : IsClosed (locus ((F : Set (Subvariety B.X)) \ S)) :=
        F.finite_toSet.diff.isClosed_biUnion (fun Y _ => Y.isClosed)
      have he : x ∉ locus ((F : Set (Subvariety B.X)) \ S) := by
        intro hh
        obtain ⟨Y,⟨hY,hy⟩,hx⟩ := mem_iUnion₂.mp hh
        exact hy ⟨hY,hx⟩
      have hs : B.M.Near x (fun y => f y = 0 → y ∈ locus S) := by
        refine (h.and (B.M.near_of_isOpen hc.isOpen_compl he)).mono fun y hy hz => ?_
        obtain ⟨Y,hY,hh⟩ := hy.1 hz
        have hh' : Y ∈ S := by
          by_contra he
          exact hy.2 (mem_iUnion₂.mpr ⟨Y,⟨hY,he⟩,hh⟩)
        exact mem_iUnion₂.mpr ⟨Y,hh',hh⟩
      obtain ⟨Y,hY,hd⟩ := exists_large hp hS.countable hf hx hs
      exact ⟨Y,hY,by omega⟩
  obtain ⟨Y,⟨hy,hy'⟩,hY⟩ := hh
  have hl := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole Y) (fun he => hn (he ▸ hy)))
  have hd : sdim (whole B.X) = d := dimension p hp
  exact ⟨Y,hy,by omega,hy'⟩

end
end ZilberPink.Coordinates.ScalarIncidence
