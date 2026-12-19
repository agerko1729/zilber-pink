import ZilberPink.EllipticFactorPattern
import ZilberPink.EllipticFactorDimension

/-!
# Finite fibers over a set of representatives of the period classes
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

abbrev line : ModelObj := ⟨Space twice,2,model twice,smooth twice⟩

variable {I : Type} [Finite I] {S D : ModelObj} {f : I → S.X → Space twice}
    {Y : Subvariety S.X} {u : I → ℂ} (h : Pattern f Y u)
    {g : S.X → D.X} (hi : Function.Injective (fun x => (g x,values f x)))
include h hi

theorem Pattern.finite_fiber {k : ℕ} {v : Fin k → I}
    (hv : ∀ i, u i ∉ exceptional → ∃ j, PeriodMatch (u (v j)) (u i))
    (b : (D.power line k).X) :
    (ProjectiveModel.fiberIn (S.powerMap D line g (f ∘ v)) Y b).Finite := by
  let F := S.powerMap D line g (f ∘ v)
  let A := ProjectiveModel.fiberIn F Y b
  have h₀ (x : S.X) (hx : x ∈ A) : g x = D.param line k b := by
    rw [← show F x = b from hx.2]
    exact (S.param_powerMap D line g (f ∘ v) x).symm
  have hs (x : S.X) (hx : x ∈ A) (j : Fin k) : f (v j) x = D.slot line k j b := by
    rw [← show F x = b from hx.2]
    exact (S.slot_powerMap D line g (f ∘ v) j x).symm
  have ht (i : I) : ((fun x => values f x i) '' A).Finite := by
    by_cases hc : u i ∈ exceptional
    · exact (finite_singleton (u i)).subset (by
        rintro _ ⟨x,hx,rfl⟩
        exact h.fixed i hc x hx.1)
    obtain ⟨j,hj⟩ := hv i hc
    obtain ⟨G,hG,hr⟩ := h.curve _ i hj
    apply ((G.finite_slice hG 0 (coord (D.slot line k j b))).image (fun y => coord y.snd)).subset
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨edge f (v j) i x,⟨hr x hx.1,congrArg coord (hs x hx j)⟩,rfl⟩
  apply (((finite_singleton (D.param line k b)).prod (Set.Finite.pi' ht)).preimage hi.injOn).subset
  exact fun x hx => ⟨h₀ x hx,fun i => ⟨x,hx,rfl⟩⟩

theorem Pattern.dimension (hg : S.M.RegularInCharts D.M g)
    (hf : ∀ i, S.M.RegularInCharts line.M (f i)) :
    sdim Y ≤ sdim (whole D.X) + (parameterClasses u).ncard := by
  obtain ⟨v,hv⟩ := exists_representatives u
  let F := S.powerMap D line g (f ∘ v)
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  have hd := S.dim_le_of_finite_fiber (D.power line _)
    (S.regular_powerMap D line hg (fun i => hf (v i))) hx (h.finite_fiber hi hv (F x))
  rw [D.dim_power,show sdim (whole line.X) = 1 from sdim_whole twice,mul_one] at hd
  exact hd

end
end ZilberPink.Legendre.Factors
