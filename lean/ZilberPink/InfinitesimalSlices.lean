import ZilberPink.InfinitesimalProjection

/-!
# Centering an analytic slice through a nearby point
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}


variable {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n}
    {g : Vec n → Space d l} {u : Vec n → Fin l → ℂ} {x : ℂ}
local notation "k₀" => algebraicClosure ℚ ℂ

open ConstantRank
variable {q k : ℕ} {f : Vec n → Vec q} {a : Vec n}
    {Y : Type}
    {M : Vec n → Y}

/-- Center a slice over the selected coordinates. Every nearby
value on the fiber is reached, as a germ. -/
theorem image_slice (s : Fin k → Fin q) (hs : ImageChart M f (select s) a) (hf : AnalyticAt ℂ f a) :
    ∃ b : Vec k → Vec n, AnalyticAt ℂ b 0 ∧ b 0 = a ∧
      (∀ᶠ t in 𝓝 0, M (b t) = M a ∧ select s (f (b t)) = t + select s (f a)) ∧
      (∀ᶠ y in 𝓝 a, M y = M a → f (b (select s (f y) - select s (f a))) = f y) ∧
      Injective (fderiv ℂ (f ∘ b) 0) := by
  obtain ⟨B,hB,h₀,h₁,h₂⟩ := hs
  let u := select s (f a)
  let T := fun t => t + u
  have hT : AnalyticAt ℂ T 0 := analyticAt_id.add analyticAt_const
  have hz : T 0 = u := zero_add u
  let b := B ∘ T
  have hb : AnalyticAt ℂ b 0 := hB.comp_of_eq hT hz
  have he : b 0 = a := (congrArg B hz).trans h₀
  have hd : Tendsto T (𝓝 0) (𝓝 u) := hz ▸ hT.continuousAt.tendsto
  have hu := hd.eventually h₁
  refine ⟨b,hb,he,hu,?_,?_⟩
  · filter_upwards [h₂] with y hy h
    simpa only [b,T,u,Function.comp_apply,sub_add_cancel] using hy h
  have hk : (select s) ∘ f ∘ b =ᶠ[𝓝 0] T := hu.mono fun _ h => h.2
  have hh := ((select s).hasFDerivAt.comp 0 (hf.comp_of_eq hb he).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hk.symm
  have hl := hh.unique ((hasFDerivAt_id (𝕜 := ℂ) 0).add_const u)
  exact LeftInverse.injective (show LeftInverse (select s) (fderiv ℂ (f ∘ b) 0) from fun w => DFunLike.congr_fun hl w)

/-- An arithmetic germ can be pulled back through any germ passing
through a sufficiently nearby point (including one of different dimension). -/
theorem nearby_regular {F : Vec n → ℂ} (hF : RegularOverAlgebraics C.g F) :
    ∀ᶠ a in 𝓝 0, ∀ (k : ℕ) (b : Vec k → Vec n), Tendsto b (𝓝 0) (𝓝 a) →
      RegularOverAlgebraics (C.g ∘ b) (F ∘ b) := by
  obtain ⟨p,q,h⟩ := hF
  filter_upwards [eventually_eventually_nhds.mpr h] with a ha k b hb
  exact ⟨p,q,hb.eventually ha⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
