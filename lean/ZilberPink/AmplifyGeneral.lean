import ZilberPink.AmplifyClasses
import ZilberPink.AmplifySeparation

/-!
# Enlarging the orbit drop by adjoining constant elliptic factors
-/

namespace ZilberPink.Legendre.Factors

open Set Function Coordinates AffineLine PeriodSquare
noncomputable section

variable {n : ℕ} {D : ModelObj} {f : Fin n → D.X → Space twice}

theorem exists_amplification_of_separation (hf : ∀ i, D.M.RegularInCharts L (f i))
    (hi : ∀ i, ∃ x y, f i x ≠ f i y)
    (hs : ∀ i j, i ≠ j → ∃ x, coord (f i x) ∈ exceptional ∧ coord (f j x) ∉ exceptional)
    (z : D.X) : ∃ W : WeightedVariation D.M 1,
      (n:ℤ) ≤ W.V.data.a (whole D.X) - W.V.pointOrbitRank z := by
  let g : Fin (n+n) → D.X → Space twice := Fin.append f (fun i _ => f i z)
  let a : Fin n → Fin (n+n) := Fin.castAdd n
  let b : Fin (n+n) → Fin (n+n) := Fin.append (Fin.natAdd n) (Fin.natAdd n)
  have ha (i) : g (a i) = f i := Fin.append_left ..
  have hb (j) (x) : g (b j) x = g j z := by
    induction j using Fin.addCases with
    | left j => simp only [g,b,Fin.append_left,Fin.append_right]
    | right j => simp only [g,b,Fin.append_right]
  have hg (i) : D.M.RegularInCharts L (g i) := by
    induction i using Fin.addCases with
    | left i => simpa only [g,Fin.append_left] using hf i
    | right i => simpa only [g,Fin.append_right] using D.M.regular_const L (f i z)
  have hi' (i) : ∃ x y, g (a i) x ≠ g (a i) y := by rw [ha]; exact hi i
  let P := fun i => parameter (hg i)
  let W := system (fun i => (P i).charts)
  have hW : Parameters W (values g) := ofParameters P
  obtain ⟨x,hx,h⟩ := exists_pattern hg (whole D.X)
  have hk : n + (parameterClasses (values g z)).ncard ≤ (parameterClasses (values g x)).ncard := by
    refine count_more_classes a b (fun i => h.nonexceptional (hi' i)) (fun j => congrArg coord (hb j x)) ?_ ?_
    · intro i j he
      by_contra hn
      obtain ⟨t,ht,hu⟩ := hs i j hn
      rw [← ha i] at ht
      rw [← ha j] at hu
      exact h.separate_varying hg (hi' i) (hi' j) ht hu he
    exact fun i j => h.separate_constant hg (hi' i) (g j z) (hb j)
  have hm := (W.V.domain_isGreatest (whole D.X)).2 ⟨x,hx,rfl⟩
  rw [hW.rank x] at hm
  refine ⟨W,?_⟩
  rw [hW.rank z]
  omega

end
end ZilberPink.Legendre.Factors
