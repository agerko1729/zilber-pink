import ZilberPink.GenericFibers
import ZilberPink.SpreadParameter

/-!
# Equations on the closure of a generic fiber

The parameter codes the closed condition being tested. This
allows testing a pair of points before specializing an invariant
collision locus to the marked fiber.
-/

namespace ZilberPink.Coordinates.Spread.Parameter

open ProjectiveModel Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Parameter} {A : Condition} (h : P.Codes A) (hs : M.StableOverAlgebraics)

include h in
theorem Codes.on_closure [LocallyCompactSpace M.Points]
    {f : X → P.D.X} {g : X → A.B.X} (hf : M.RegularInCharts P.D.M f) (hg : M.RegularInCharts A.B.M g)
    (he : ∀ σ x, f (hs.act σ x) = P.stable.act σ (f x))
    (he' : ∀ σ x, g (hs.act σ x) = A.stable.act σ (g x))
    {S : Set X} (hc : IsLocallyClosed S) (hi : ∀ σ, MapsTo (hs.act σ) S S)
    (hm : MapsTo f S (P.D.M.arithmeticClosure {P.b}))
    (h₀ : ∀ y ∈ S, f y = P.b → g y ∈ A.A) {x : X} (hx : x ∈ closure S) (hb : f x = P.b) :
    g x ∈ A.A := by
  obtain ⟨R,hcR,hiR,hbR⟩ := h
  let F : X → P.D.M.Product A.B.M := fun y => ⟨f y,g y⟩
  let U := F ⁻¹' Rᶜ
  have hu : IsOpen U := hcR.isOpen_compl.preimage (hf.segreMk hg).continuous
  have hiU (σ : ArithmeticAut) : MapsTo (hs.act σ) U U := by
    intro y hy hh
    have ht := hiR σ.symm (show F (hs.act σ y) ∈ R from hh)
    rw [P.D.M.act_segre A.B.M P.stable A.stable] at ht
    simp only [F,he,he',StableOverAlgebraics.act_symm,Homeomorph.symm_apply_apply] at ht
    exact hy ht
  by_contra hn
  have hxU : x ∈ U := by
    change Product.mk (f x) (g x) ∉ R
    rwa [hb,hbR]
  have hcl : x ∈ closure (S ∩ U) :=
    mem_closure_iff_frequently.mpr ((mem_closure_iff_frequently.mp hx).and_eventually (hu.mem_nhds hxU))
  obtain ⟨y,⟨hy,hy'⟩,hfy⟩ := hs.exists_solution_of_mem_closure P.stable hf.continuous he
    (hc.inter hu.isLocallyClosed) (fun σ _ ht => ⟨hi σ ht.1,hiU σ ht.2⟩) hcl
    (show MapsTo f (S ∩ U) (P.D.M.arithmeticClosure {f x}) from by rw [hb]; exact fun _ h => hm h.1)
  change Product.mk (f y) (g y) ∉ R at hy'
  rw [hfy,hb,hbR] at hy'
  exact hy' (h₀ y hy (hfy.trans hb))

end ZilberPink.Coordinates.Spread.Parameter
