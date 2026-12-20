import ZilberPink.CMSweepDetector
import ZilberPink.AmplifyLine
import ZilberPink.DisjointCuspClass
import ZilberPink.MTPullbackRanks

/-!
# Detecting arithmetic slices with translated elliptic systems
-/

namespace ZilberPink.Coordinates.CMSweep

open Set WeightedVariation AffinePrincipal Legendre Legendre.Factors Legendre.PeriodSquare
noncomputable section
variable {n : ℕ} (b : ℕ) (h : Amplify.cut b n ≠ 0)

def letter (i : Fin n) : WeightedVariation (Amplify.base b h).M 1 :=
  elliptic (parameter (Amplify.regular b h i)).charts

theorem letters_rank : (n:ℤ) ≤ (sum (List.ofFn (letter b h))).V.data.a (whole (Amplify.base b h).X) := by
  let P := fun i => parameter (Amplify.regular b h i)
  let W := system (fun i => (P i).charts)
  have hW : Parameters W (values (Amplify.translate b h)) := ofParameters P
  obtain ⟨x,hx,hp⟩ := exists_pattern (Amplify.regular b h) (whole (Amplify.base b h).X)
  have hh : DisjointCusp.Free (values (Amplify.translate b h) x) := by
    refine ⟨fun i => hp.nonexceptional (Amplify.nonconstant b h i),fun i j hn => ?_⟩
    obtain ⟨t,ht,hu⟩ := Amplify.separate b h i j hn
    exact hp.separate_varying (Amplify.regular b h) (Amplify.nonconstant b h i) (Amplify.nonconstant b h j) ht hu
  have hm := (W.V.domain_isGreatest (whole (Amplify.base b h).X)).2 ⟨x,hx,rfl⟩
  rw [hW.rank x,hh.rank,Nat.card_fin] at hm
  exact hm

variable {S : ModelObj} {π : S.X → (Amplify.base b h).X} (hπ : S.M.RegularInCharts (Amplify.base b h).M π)

theorem exists_translated_detector (V : WeightedVariation S.M 1) {Y : Subvariety S.X}
    (hy : hπ.imageClosure Y = whole (Amplify.base b h).X) (hn : V.V.data.a Y < n) :
    ∃ i : Fin n, ∃ U, Detects V Y U (pullback hπ (letter b h i)) := by
  let L := List.ofFn (letter b h)
  have hr : (sum (L.map (pullback hπ))).V.data.a Y = (sum L).V.data.a (whole (Amplify.base b h).X) := by
    rw [← pullback_sum]
    exact ((sum L).V.pullback_ranks hπ (Amplify.base b h).smooth Y).2.trans (congrArg _ hy)
  obtain ⟨E,he,U,hu⟩ := exists_detector V Y (L.map (pullback hπ)) (hr.symm ▸ hn.trans_le (letters_rank b h))
  obtain ⟨F,hf,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  exact ⟨i,U,hu⟩

theorem letter_zero (i : Fin n) {Z : Subvariety S.X}
    (he : ∀ y ∈ (Z : Set S.X), AffineLine.coord (Amplify.translate b h i (π y)) ∈ exceptional) :
    (pullback hπ (letter b h i)).V.data.a Z = 0 := by
  obtain ⟨x,hx,hr⟩ := ((pullback hπ (letter b h i)).V.domain_isGreatest Z).1
  rw [← hr]
  exact ((parameter (Amplify.regular b h i)).rank_zero (π x)).mpr (he x hx)

end
end ZilberPink.Coordinates.CMSweep
